/** Pure BFS shortest-path planner shared by the Web Worker and Vitest tests. */
export function bfsShortestPath(adjacency: number[][], start: number, goal: number): number[] {
  if (start === goal) return [start];
  if (start < 0 || goal < 0 || start >= adjacency.length || goal >= adjacency.length) return [];

  const visited = new Uint8Array(adjacency.length);
  const prev = new Int32Array(adjacency.length).fill(-1);
  const queue: number[] = [start];
  visited[start] = 1;

  let head = 0;
  while (head < queue.length) {
    const cur = queue[head++];
    const nbrs = adjacency[cur] ?? [];
    for (let i = 0; i < nbrs.length; i++) {
      const nxt = nbrs[i];
      if (!visited[nxt]) {
        visited[nxt] = 1;
        prev[nxt] = cur;
        if (nxt === goal) {
          const path: number[] = [goal];
          let p = cur;
          while (p !== -1) {
            path.push(p);
            p = prev[p];
          }
          path.reverse();
          return path;
        }
        queue.push(nxt);
      }
    }
  }
  return [];
}
