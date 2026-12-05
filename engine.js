/*!
 * Gomoku Engine (15x15, freestyle rule)
 * - incremental line evaluation
 * - precomputed point-pattern table (base-4 encoded 9-cell lines)
 * - iterative deepening alpha/beta with transposition table
 * - VCF (victory by continuous fours) forced-win search
 *
 * Classic script: exposes global `Gomoku`; also works with require() in Node.
 */
(function (global) {
  'use strict';

  var N = 15;
  var NN = 225;
  var EMPTY = 0, BLACK = 1, WHITE = 2, WALL = 3;

  var DX = [1, 0, 1, 1];
  var DY = [0, 1, 1, -1];

  function otherColor(c) { return c === BLACK ? WHITE : BLACK; }

  /* ------------------------------------------------------------------ *
   * 1. Precompute every maximal line (length >= 5) and a cell -> line map
   * ------------------------------------------------------------------ */
  var lines = [];                       // array of Int16Array of cell indices
  var lineOf = new Int16Array(NN * 4).fill(-1);   // cell*4+dir -> line index

  (function buildLines() {
    for (var d = 0; d < 4; d++) {
      var dx = DX[d], dy = DY[d];
      for (var y = 0; y < N; y++) {
        for (var x = 0; x < N; x++) {
          var bx = x - dx, by = y - dy;
          if (bx >= 0 && bx < N && by >= 0 && by < N) continue; // not a line start
          var cells = [];
          var cx = x, cy = y;
          while (cx >= 0 && cx < N && cy >= 0 && cy < N) {
            cells.push(cy * N + cx);
            cx += dx; cy += dy;
          }
          if (cells.length < 5) continue;
          var idx = lines.length;
          lines.push(Int16Array.from(cells));
          for (var i = 0; i < cells.length; i++) lineOf[cells[i] * 4 + d] = idx;
        }
      }
    }
  })();

  /* ------------------------------------------------------------------ *
   * 2. Point pattern table.
   * For one direction, the 8 neighbours (distance 1..4 on both sides) are
   * encoded base-4 (0 empty, 1 black, 2 white, 3 wall). 4^8 = 65536 codes.
   * The table yields a score for "colour X plays the centre cell".
   * ------------------------------------------------------------------ */
  var PT_CODES = 65536;

  // score added for a 5-window that contains `n` stones of the colour and
  // no opponent / wall:  five, four, three, two, one
  var W5 = [0, 1, 40, 900, 45000, 4000000];

  var attackTable = new Int32Array(PT_CODES * 2);

  (function buildTable() {
    var vals = new Int32Array(9);
    for (var code = 0; code < PT_CODES; code++) {
      var c = code;
      for (var i = 0; i < 8; i++) {
        vals[i < 4 ? i : i + 1] = c & 3;   // skip centre (index 4)
        c >>= 2;
      }
      for (var col = 1; col <= 2; col++) {
        vals[4] = col;
        var score = 0;
        for (var ws = 0; ws < 5; ws++) {
          var cnt = 0, ok = true;
          for (var k = ws; k < ws + 5; k++) {
            var v = vals[k];
            if (v === WALL || v === (col === 1 ? 2 : 1)) { ok = false; break; }
            if (v === col) cnt++;
          }
          if (ok) score += W5[cnt];
        }
        attackTable[code * 2 + (col - 1)] = score;
      }
    }
  })();

  var CODE_MUL = [1, 4, 16, 64, 256, 1024, 4096, 16384];

  /* ------------------------------------------------------------------ *
   * 3. Evaluation weights for the whole-board incremental score
   * ------------------------------------------------------------------ */
  var EW = [0, 8, 120, 1500, 95000, 10000000];

  /* ------------------------------------------------------------------ *
   * 4. Zobrist keys
   * ------------------------------------------------------------------ */
  var ZOB1 = new Int32Array(NN * 2);
  var ZOB2 = new Int32Array(NN * 2);
  (function seedZobrist() {
    var s = 0x9e3779b9 | 0;
    function rnd() {
      // xorshift32
      s ^= s << 13; s |= 0;
      s ^= s >>> 17;
      s ^= s << 5; s |= 0;
      return s;
    }
    for (var i = 0; i < NN * 2; i++) { ZOB1[i] = rnd(); ZOB2[i] = rnd(); }
  })();

  var now = (typeof performance !== 'undefined' && performance.now)
    ? function () { return performance.now(); }
    : function () { return Date.now(); };

  var WIN_SCORE = 1e8;
  var INF = 1e9;
  var FIVE_SCORE = 1500000;   // a point score above this completes five
  var FOUR_SCORE = 30000;     // a point score above this makes a four

  /* ================================================================== *
   * Engine factory
   * ================================================================== */
  function createEngine(opts) {
    opts = opts || {};
    var QEXT = opts.qext === undefined ? 0 : opts.qext;        // 末端冲四延伸层数（0 = 关；A/B 实测开 4 层更弱，已关）

    var board = new Int8Array(NN);
    var cand = new Uint8Array(NN);          // number of stones within distance 2
    var lineScore = new Float64Array(lines.length);
    var total = 0;                          // black score - white score
    var stoneCount = 0;

    var hash1 = 0, hash2 = 0;

    // move stacks used by make/unmake (search)
    var CAP = 240;
    var stMove = new Int16Array(CAP);
    var stColor = new Int8Array(CAP);
    var stCand = new Uint8Array(CAP);
    var sp = 0;

    // public move list (for the UI)
    var moves = [];                          // [{p, color}]

    /* ---------------- line evaluation ---------------- */
    function computeLineScore(li) {
      var cells = lines[li];
      var L = cells.length;
      var b = 0, w = 0;
      for (var i = 0; i + 5 <= L; i++) {
        var cb = 0, cw = 0;
        for (var j = 0; j < 5; j++) {
          var v = board[cells[i + j]];
          if (v === BLACK) cb++; else if (v === WHITE) cw++;
        }
        if (cb && cw) continue;
        if (cb) b += EW[cb]; else if (cw) w += EW[cw];
      }
      return b - w;
    }

    function updateLines(p) {
      for (var d = 0; d < 4; d++) {
        var li = lineOf[p * 4 + d];
        if (li < 0) continue;
        total -= lineScore[li];
        var s = computeLineScore(li);
        lineScore[li] = s;
        total += s;
      }
    }

    /* ---------------- candidate bookkeeping ---------------- */
    function bumpCand(p, delta) {
      var x = p % N, y = (p / N) | 0;
      for (var dy = -2; dy <= 2; dy++) {
        var ny = y + dy;
        if (ny < 0 || ny >= N) continue;
        for (var dx = -2; dx <= 2; dx++) {
          if (dx === 0 && dy === 0) continue;
          var nx = x + dx;
          if (nx < 0 || nx >= N) continue;
          var idx = ny * N + nx;
          if (board[idx] === EMPTY) cand[idx] += delta;
        }
      }
    }

    /* ---------------- make / unmake ---------------- */
    function make(p, color) {
      stMove[sp] = p; stColor[sp] = color; stCand[sp] = cand[p]; sp++;
      board[p] = color;
      cand[p] = 0;
      stoneCount++;
      hash1 ^= ZOB1[p * 2 + (color - 1)];
      hash2 ^= ZOB2[p * 2 + (color - 1)];
      updateLines(p);
      bumpCand(p, 1);
    }

    function unmake() {
      sp--;
      var p = stMove[sp], color = stColor[sp];
      board[p] = EMPTY;
      stoneCount--;
      hash1 ^= ZOB1[p * 2 + (color - 1)];
      hash2 ^= ZOB2[p * 2 + (color - 1)];
      updateLines(p);
      bumpCand(p, -1);
      cand[p] = stCand[sp];
    }

    /* ---------------- pattern scoring ---------------- */
    function pointScore(p, color) {
      var x = p % N, y = (p / N) | 0;
      var s = 0, ci = color - 1;
      for (var d = 0; d < 4; d++) {
        var dx = DX[d], dy = DY[d];
        var code = 0, bi = 0;
        for (var k = -4; k <= 4; k++) {
          if (k === 0) continue;
          var nx = x + dx * k, ny = y + dy * k;
          var v = (nx < 0 || nx >= N || ny < 0 || ny >= N) ? WALL : board[ny * N + nx];
          code += v * CODE_MUL[bi++];
        }
        s += attackTable[code * 2 + ci];
      }
      return s;
    }

    function makesFive(p, color) {
      var x = p % N, y = (p / N) | 0;
      for (var d = 0; d < 4; d++) {
        var dx = DX[d], dy = DY[d];
        var cnt = 1;
        for (var s1 = 1; s1 <= 4; s1++) {
          var nx = x + dx * s1, ny = y + dy * s1;
          if (nx < 0 || nx >= N || ny < 0 || ny >= N || board[ny * N + nx] !== color) break;
          cnt++;
        }
        for (var s2 = 1; s2 <= 4; s2++) {
          var mx = x - dx * s2, my = y - dy * s2;
          if (mx < 0 || mx >= N || my < 0 || my >= N || board[my * N + mx] !== color) break;
          cnt++;
        }
        if (cnt >= 5) return true;
      }
      return false;
    }

    function winningCells(color, out) {
      out.length = 0;
      for (var p = 0; p < NN; p++) {
        if (board[p] !== EMPTY || cand[p] === 0) continue;
        if (pointScore(p, color) >= FIVE_SCORE) out.push(p);
      }
      return out;
    }

    /* ---------------- move generation ---------------- */
    function genMoves(color, limit) {
      var opp = otherColor(color);
      var list = [];
      for (var p = 0; p < NN; p++) {
        if (board[p] !== EMPTY || cand[p] === 0) continue;
        var x = p % N, y = (p / N) | 0;
        var atk = 0, def = 0;
        for (var d = 0; d < 4; d++) {
          var dx = DX[d], dy = DY[d];
          var code = 0, bi = 0;
          for (var k = -4; k <= 4; k++) {
            if (k === 0) continue;
            var nx = x + dx * k, ny = y + dy * k;
            var v = (nx < 0 || nx >= N || ny < 0 || ny >= N) ? WALL : board[ny * N + nx];
            code += v * CODE_MUL[bi++];
          }
          atk += attackTable[code * 2 + (color - 1)];
          def += attackTable[code * 2 + (opp - 1)];
        }
        list.push({ p: p, s: atk + def * 0.9, a: atk });
      }
      list.sort(function (u, v) { return v.s - u.s; });
      if (list.length > limit) list.length = limit;
      return list;
    }

    /* ---------------- opening variety ---------------- */
    var OPEN_W = [0.5, 0.3, 0.2];
    function openingPick(color) {
      var list = genMoves(color, 6);
      if (!list.length) return -1;
      var n = Math.min(OPEN_W.length, list.length);
      var r = Math.random(), acc = 0;
      for (var i = 0; i < n; i++) {
        acc += OPEN_W[i];
        if (r <= acc) return list[i].p;
      }
      return list[0].p;
    }

    /* ---------------- transposition table ---------------- */
    var TT_BITS = 17;
    var TT_SIZE = 1 << TT_BITS;
    var TT_MASK = TT_SIZE - 1;
    var ttKey = new Int32Array(TT_SIZE);
    var ttDepth = new Int8Array(TT_SIZE);
    var ttFlag = new Int8Array(TT_SIZE);     // 0 empty, 1 exact, 2 lower, 3 upper
    var ttScore = new Float64Array(TT_SIZE);
    var ttMove = new Int16Array(TT_SIZE);

    function ttStore(depth, flag, score, move, ply) {
      var idx = hash1 & TT_MASK;
      var s = score;
      if (s > WIN_SCORE - 1000) s += ply;
      else if (s < -WIN_SCORE + 1000) s -= ply;
      if (ttDepth[idx] > depth && ttKey[idx] === hash2 && ttFlag[idx] !== 0) return;
      ttKey[idx] = hash2;
      ttDepth[idx] = depth;
      ttFlag[idx] = flag;
      ttScore[idx] = s;
      ttMove[idx] = move;
    }

    function ttProbe(depth, alpha, beta, ply) {
      var idx = hash1 & TT_MASK;
      if (ttFlag[idx] === 0 || ttKey[idx] !== hash2 || ttDepth[idx] < depth) return null;
      var s = ttScore[idx];
      if (s > WIN_SCORE - 1000) s -= ply;
      else if (s < -WIN_SCORE + 1000) s += ply;
      var f = ttFlag[idx];
      if (f === 1) return s;
      if (f === 2 && s >= beta) return s;
      if (f === 3 && s <= alpha) return s;
      return null;
    }

    /* ---------------- search ---------------- */
    var nodes = 0;
    var deadline = 0;
    var aborted = false;
    var rootBest = -1;
    var rootFilter = null;      // 无敌模式的根着法白名单
    var rootBreadth = 0;        // 根节点候选宽度（0 = 用默认 12）
    var ROOT_FILTER_W = 32;     // 有白名单时先生成的根候选数（过滤后再截断）

    function negamax(depth, alpha, beta, color, ply, ext) {
      ext = ext || 0;
      nodes++;
      if ((nodes & 2047) === 0 && now() > deadline) { aborted = true; return 0; }
      if (aborted) return 0;

      var evalFor = (color === BLACK ? total : -total);

      var ttMv = -1;
      var extending = false;
      var list;
      if (depth > 0) {
        // 根节点绝不走置换表「直接返回」：上一手的搜索很可能把当前局面存过（深度还不小），
        // 一旦在这里 return，rootBest 就不会被设置，整轮迭代变成空转，最后退回启发式首选。
        if (ply !== 0) {
          var probe = ttProbe(depth, alpha, beta, ply);
          if (probe !== null) return probe;
        }
        ttMv = (ttKey[hash1 & TT_MASK] === hash2) ? ttMove[hash1 & TT_MASK] : -1;
        // 根节点：先按白名单过滤，再截断。顺序反了会把「安全但启发分不高」的着法整批丢掉，
        // 极端情况下根列表直接变空 → 搜索一层都没算 → 退回启发式首选（就是「乱下」）。
        var rootWide = (ply === 0 && rootFilter) ? Math.max(ROOT_FILTER_W, rootBreadth || 0) : 0;
        list = genMoves(color,
          rootWide ? rootWide
            : ((ply === 0 && rootBreadth) ? rootBreadth : (depth >= 4 ? 12 : 9)));
        if (ply === 0 && rootFilter) {
          var keep = [];
          for (var q = 0; q < list.length; q++) if (rootFilter.indexOf(list[q].p) >= 0) keep.push(list[q]);
          list = keep;
          var cap = rootBreadth || 12;
          if (list.length > cap) list.length = cap;
        }
      } else {
        // 末端「冲四延伸」：只沿强制着法（成五/冲四）再往下算，避免被连续冲四做死
        if (ext >= QEXT) return evalFor;
        list = fourMoves(color, 6);
        if (list.length === 0) return evalFor;
        extending = true;
      }
      if (list.length === 0) return evalFor;

      // put the TT move first
      if (ttMv >= 0) {
        for (var i = 0; i < list.length; i++) {
          if (list[i].p === ttMv) {
            var tmp = list[0]; list[0] = list[i]; list[i] = tmp;
            break;
          }
        }
      }

      var best = -INF;
      var bestMove = -1;
      var alpha0 = alpha;
      var opp = otherColor(color);
      var nextDepth = extending ? 0 : depth - 1;
      var nextExt = extending ? ext + 1 : ext;

      for (var j = 0; j < list.length; j++) {
        var p = list[j].p;
        make(p, color);
        var v;
        if (makesFive(p, color)) {
          v = WIN_SCORE - ply;
        } else {
          v = -negamax(nextDepth, -beta, -alpha, opp, ply + 1, nextExt);
        }
        unmake();
        if (aborted) return 0;

        if (v > best) {
          best = v; bestMove = p;
          if (ply === 0 && v > alpha0) rootBest = p;
        }
        if (v > alpha) alpha = v;
        if (alpha >= beta) break;
      }

      if (!extending) {
        var flag = best <= alpha0 ? 3 : (best >= beta ? 2 : 1);
        ttStore(depth, flag, best, bestMove, ply);
      }
      return best;
    }

    /* ---------------- VCF ---------------- */
    var vcfNodes = 0;
    var vcfCap = 6000;

    function fourMoves(color, limit) {
      var out = [];
      for (var p = 0; p < NN; p++) {
        if (board[p] !== EMPTY || cand[p] === 0) continue;
        var s = pointScore(p, color);
        if (s >= FIVE_SCORE) out.push({ p: p, s: 1e9 });
        else if (s >= FOUR_SCORE) out.push({ p: p, s: s });
      }
      out.sort(function (u, v) { return v.s - u.s; });
      if (limit && out.length > limit) out.length = limit;
      return out;
    }

    var tmpWin = [];

    function vcf(color, depth) {
      if (vcfNodes >= vcfCap) return -1;
      if ((++vcfNodes & 255) === 0 && now() > deadline) return -1;
      var opp = otherColor(color);

      // immediate five
      winningCells(color, tmpWin);
      if (tmpWin.length) return tmpWin[0];
      if (depth <= 0) return -1;

      var cands = fourMoves(color);
      for (var i = 0; i < cands.length; i++) {
        var p = cands[i].p;
        make(p, color);
        if (makesFive(p, color)) { unmake(); return p; }
        var myWins = winningCells(color, []);
        var ok = false;
        if (myWins.length >= 2) {
          ok = true;                       // double four: unstoppable
        } else if (myWins.length === 1) {
          var oppWins = winningCells(opp, []);
          if (oppWins.length === 0) {
            var blk = myWins[0];
            make(blk, opp);
            if (!makesFive(blk, opp) && vcf(color, depth - 1) >= 0) ok = true;
            unmake();
          }
        }
        unmake();
        if (ok) return p;
      }
      return -1;
    }

    /* ---------------- public: best move ---------------- */
    function bestMove(color, timeMs, maxDepth, strong, onDepth) {
      timeMs = timeMs || 1000;
      maxDepth = maxDepth || 16;
      strong = !!strong;
      var t0 = now();
      deadline = t0 + timeMs;
      aborted = false;
      nodes = 0;
      rootBest = -1;
      rootFilter = null;
      rootBreadth = strong ? 14 : 0;

      if (stoneCount === 0) {
        return { move: (7 * N + 7), score: 0, depth: 1, nodes: 0, time: 0, reason: 'opening' };
      }

      // 1. win now
      var w = winningCells(color, []);
      if (w.length) {
        return { move: w[0], score: WIN_SCORE, depth: 1, nodes: 0, time: now() - t0, reason: 'win' };
      }
      // 2. block opponent five
      var ow = winningCells(otherColor(color), []);
      if (ow.length === 1) {
        return { move: ow[0], score: 0, depth: 1, nodes: 0, time: now() - t0, reason: 'block' };
      }
      if (ow.length > 1) {
        // 对手有两个成五点（活四 / 双四）：我这一手挡得住一个、挡不住两个，必输。
        // 不烧时间，直接认输（自己能不能先成五上面已经查过了）。
        return { move: -1, resign: ow[0], score: -WIN_SCORE, depth: 1, nodes: 0, time: now() - t0, reason: 'lost' };
      }

      // 3. VCF（无敌模式算得更深；30 秒长考时再翻倍）
      vcfNodes = 0;
      var longThink = timeMs >= 20000;
      if (strong) vcfCap = longThink ? 60000 : 20000;
      var vcfMove = vcf(color, strong ? (longThink ? 22 : 18) : 14);
      if (strong) vcfCap = 6000;
      if (vcfMove >= 0) {
        return { move: vcfMove, score: WIN_SCORE, depth: 0, nodes: vcfNodes, time: now() - t0, reason: 'vcf' };
      }

      // 3.1 防守筛选：把「走完让对手双五 / 对手还能连环冲四杀」的着法从根节点剔掉。
      //     比旧的「发现危险就直接返回浅层着法」高明：这里只缩小根节点范围，后面照样跑完整搜索。
      if (stoneCount >= 10 && now() < deadline) {
        var oppS = otherColor(color);
        var wide = genMoves(color, longThink ? 26 : (timeMs >= 2500 ? 24 : (timeMs >= 800 ? 18 : 14)));
        var safeList = [];
        var savedCapS = vcfCap;
        vcfCap = longThink ? 6000 : (timeMs >= 2500 ? 1500 : (timeMs >= 800 ? 800 : 300));
        var oppVcfDepth = longThink ? 20 : 14;
        var checkedAll = true;
        for (var wi = 0; wi < wide.length; wi++) {
          if (now() >= deadline) { checkedAll = false; break; }
          var wp = wide[wi].p;
          make(wp, color);
          var safeMove;
          if (makesFive(wp, color)) {
            safeMove = true;
          } else if (winningCells(oppS, []).length >= 2) {
            safeMove = false;                       // 让对手两个成五点 = 两步后必输
          } else {
            vcfNodes = 0;
            safeMove = vcf(oppS, oppVcfDepth) < 0;   // 对手还能连环冲四杀 = 不要
          }
          unmake();
          if (safeMove) safeList.push(wp);
        }
        vcfCap = savedCapS;
        if (safeList.length > 0 && safeList.length < wide.length) rootFilter = safeList;

        // 3.2 认输判定：我把所有像样的着法都试过了，每一个走完对手都还能连环冲四杀
        //     （四、四三、三三、2+2 一类的连杀），而我自己连一个冲四都做不出来去抢节奏
        //     → 这盘已经没救，不必再烧时间，直接投子。
        //     注意判据是「我走完之后」，不是「现在」——现在轮到我走，我这一手还有机会拆掉他的杀。
        if (checkedAll && safeList.length === 0 && fourMoves(color, 1).length === 0) {
          return {
            move: -1, resign: wide.length ? wide[0].p : -1,
            score: -WIN_SCORE, depth: 1, nodes: vcfNodes, time: now() - t0, reason: 'lost'
          };
        }
      }

      // 3.5 开局多样：前几手在启发分最好的几个点里随机挑一个，避免每局一模一样
      if (stoneCount <= 4) {
        var ov = openingPick(color);
        if (ov >= 0) {
          return { move: ov, score: 0, depth: 1, nodes: 0, time: now() - t0, reason: 'opening' };
        }
      }

      // 4. iterative deepening
      var best = -1, bestScore = 0, reachedDepth = 1;
      var first = genMoves(color, 18);
      if (first.length) { best = first[0].p; bestScore = 0; }
      var streak = 0, prevBest = -1;

      for (var depth = 2; depth <= maxDepth; depth++) {
        rootBest = -1;
        var itStart = now();
        var score = negamax(depth, -INF, INF, color, 0);
        if (aborted) {
          // keep the deepest fully completed iteration
          if (depth === 2 && best < 0) best = first.length ? first[0].p : best;
          break;
        }
        if (rootBest >= 0) {
          if (rootBest === prevBest) streak++; else { streak = 1; prevBest = rootBest; }
          best = rootBest;
          bestScore = score;
          reachedDepth = depth;
          if (onDepth) {           // 给界面用：每算完一层就报一次进度
            try { onDepth(depth, nodes, now() - t0, rootBest); } catch (e) { /* 界面出错不影响搜索 */ }
          }
        }
        if (score > WIN_SCORE - 1000) break;
        if (now() > deadline) break;

        // 提前收手：着法已经连续三层没变，且预算用掉了三分之一 → 再深也只是重复同一结论
        var elapsed = now() - t0;
        if (streak >= 3 && elapsed >= timeMs * 0.33) break;
        // 下一层几乎肯定算不完（本层耗时已经比剩余预算的三分之一还多）→ 不如就停在这里
        var itTime = now() - itStart;
        if (itTime * 3 > deadline - now()) break;
      }

      return {
        move: best, score: bestScore, depth: reachedDepth,
        nodes: nodes, time: now() - t0, reason: 'search'
      };
    }

    /* ---------------- public helpers ---------------- */
    function reset() {
      board.fill(0);
      cand.fill(0);
      lineScore.fill(0);
      total = 0;
      stoneCount = 0;
      moves.length = 0;
      hash1 = 0; hash2 = 0;
      sp = 0;
      ttFlag.fill(0);
      ttDepth.fill(0);
    }

    function play(p, color) {
      if (p < 0 || p >= NN || board[p] !== EMPTY) return false;
      make(p, color);
      moves.push({ p: p, color: color });
      return true;
    }

    function undoLast() {
      if (moves.length === 0) return null;
      var m = moves.pop();
      unmake();
      return m;
    }

    function findWinner() {
      for (var i = 0; i < moves.length; i++) {
        if (makesFive(moves[i].p, moves[i].color)) return moves[i].color;
      }
      return 0;
    }

    function evaluate() { return total; }

    return {
      N: N, NN: NN, EMPTY: EMPTY, BLACK: BLACK, WHITE: WHITE,
      board: board,
      reset: reset,
      play: play,
      undoLast: undoLast,
      moves: moves,
      findWinner: findWinner,
      evaluate: evaluate,
      bestMove: bestMove,
      pointScore: pointScore,
      winningCells: function (c) { return winningCells(c, []); },
      makesFive: makesFive,
      otherColor: otherColor,
      // exposed for tests / tuning
      _vcf: function (color, depth, cap) {
        if (cap) vcfCap = cap;
        vcfNodes = 0;
        return vcf(color, depth || 14);
      },
      get stoneCount() { return stoneCount; }
    };
  }

  var api = {
    createEngine: createEngine,
    N: N,
    BLACK: BLACK,
    WHITE: WHITE,
    EMPTY: EMPTY,
    otherColor: otherColor,
    // exposed for tests / tuning
    _lines: lines
  };

  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  global.Gomoku = api;
})(typeof window !== 'undefined' ? window : globalThis);
