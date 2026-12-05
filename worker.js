// 让 AI 在后台线程里算，主线程保持可交互（鼠标悬停、悔棋、动画都不卡）
// 协议：主线程 postMessage({type:'think', moves:[{p,c}...], color, time, depth, strong, tag})
//       本线程回 postMessage({type:'depth', tag, depth, nodes, ms})
//                   postMessage({type:'move', tag, move, resign, depth, nodes, reason, score, ms})
//                   postMessage({type:'ready'})   ← 脚本加载成功，主线程靠它判断 Worker 可用
importScripts('engine.js');

var G = (typeof self !== 'undefined' && self.Gomoku) ? self.Gomoku : (typeof Gomoku !== 'undefined' ? Gomoku : null);
var eng = G.createEngine();
var now = function () { return (self.performance && self.performance.now) ? self.performance.now() : Date.now(); };

self.onmessage = function (ev) {
  var d = ev.data;
  if (!d || d.type !== 'think') return;
  try {
    eng.reset();
    if (d.moves) {
      for (var i = 0; i < d.moves.length; i++) {
        var m = d.moves[i];
        // 引擎内部记的是 { p, color }；这里两种字段名都认，避免主线程传错导致整盘位置失真
        var c = (m.c != null) ? m.c : m.color;
        eng.play(m.p, c);
      }
    }
    var t0 = now();
    var r = eng.bestMove(d.color, d.time, d.depth, !!d.strong, function (depth, nodes, ms) {
      self.postMessage({ type: 'depth', tag: d.tag, depth: depth, nodes: nodes, ms: ms });
    });
    self.postMessage({
      type: 'move', tag: d.tag, move: r.move, resign: r.resign,
      depth: r.depth, nodes: r.nodes, reason: r.reason, score: r.score, ms: now() - t0
    });
  } catch (err) {
    self.postMessage({ type: 'error', tag: d.tag, message: String((err && err.message) || err) });
  }
};

// 握手信号：告诉主线程「我起来了」。主线程收不到它就会认为 Worker 不可用并退回主线程计算。
self.postMessage({ type: 'ready' });
