// 让 AI 在后台线程里算，主线程保持可交互（鼠标悬停、悔棋、动画都不卡）
// 协议：主线程 postMessage({type:'think', moves:[{p,c}...], color, time, depth, strong, tag})
//       本线程回 postMessage({type:'move', tag, move, depth, nodes, reason, score, ms})
importScripts('engine.js');

var G = (typeof self !== 'undefined' && self.Gomoku) ? self.Gomoku : (typeof Gomoku !== 'undefined' ? Gomoku : null);
var eng = G.createEngine();
var now = function () { return (self.performance && self.performance.now) ? self.performance.now() : Date.now(); };

self.onmessage = function (ev) {
  var d = ev.data;
  if (!d || d.type !== 'think') return;
  try {
    eng.reset();
    if (d.moves) for (var i = 0; i < d.moves.length; i++) eng.play(d.moves[i].p, d.moves[i].c);
    var t0 = now();
    var r = eng.bestMove(d.color, d.time, d.depth, !!d.strong, function (depth, nodes, ms) {
      self.postMessage({ type: 'depth', tag: d.tag, depth: depth, nodes: nodes, ms: ms });
    });
    self.postMessage({
      type: 'move', tag: d.tag, move: r.move, depth: r.depth, nodes: r.nodes,
      reason: r.reason, score: r.score, ms: now() - t0
    });
  } catch (err) {
    self.postMessage({ type: 'error', tag: d.tag, message: String(err && err.message || err) });
  }
};
