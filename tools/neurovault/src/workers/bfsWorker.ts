import { bfsShortestPath } from '../brain/bfs';

let adjacency: number[][] = [];

self.onmessage = (ev: MessageEvent) => {
  const msg = ev.data as
    | { type: 'init'; adjacency: number[][] }
    | { type: 'path'; reqId: number; start: number; goal: number };

  if (msg.type === 'init') {
    adjacency = msg.adjacency;
    return;
  }
  if (msg.type === 'path') {
    const path = bfsShortestPath(adjacency, msg.start, msg.goal);
    self.postMessage({ type: 'path', reqId: msg.reqId, path });
  }
};
