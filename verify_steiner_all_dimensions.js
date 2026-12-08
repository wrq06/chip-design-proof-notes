// All rights reserved. Publicly available for download and citation only.
"use strict";
const assert = require("node:assert/strict");
const [d = 4, N = 3] = process.argv.slice(2).map(Number);
assert(Number.isSafeInteger(d) && d >= 3 && Number.isSafeInteger(N) && N >= 1);
const K = 2 * (d - 1);
const zero = Array(d-1).fill(0);
const u = Array.from({length: K}, (_, i) =>
  zero.map((_, k) => k === (i >> 1) ? (i % 2 ? -1 : 1) : 0));
const p = (x, i) => [x, ...u[i % K]];
const o = x => [x, ...zero];
const T = [], adj = new Map();
const dist = (a,b) => a.reduce((s,x,i) => s+Math.abs(x-b[i]), 0);
function edge(a,b) {
  assert.equal(dist(a,b), 1);
  const ka=a.join(), kb=b.join();
  if (!adj.has(ka)) adj.set(ka, new Set());
  if (!adj.has(kb)) adj.set(kb, new Set());
  assert(!adj.get(ka).has(kb));
  adj.get(ka).add(kb); adj.get(kb).add(ka);
}
function odd(x,k) { const t=p(x,k); T.push(t); edge(o(x),t); }
for (let x=-1; x<4*N-1; ++x) edge(o(x),o(x+1));
odd(-1,1);
for (let j=0; j<N; ++j) {
  const a=j%K, b=(j+1)%K, c=(j+2)%K, x=4*j;
  odd(x+1,a); odd(x+3,c);
  for (let i=0; i<K; ++i) if (i!==a && i!==b) {
    const m = p(x,i), t=[x,...u[i].map(y=>2*y)];
    edge(o(x),m); edge(m,t); T.push(t);
  }
  const m=p(x+2,b);
  edge(o(x+2),m);
  for (let i=0; i<K; ++i) if (i!==a && i!==c) {
    const t=[x+2,...u[b].map((y,k)=>y+u[i][k])];
    edge(m,t); T.push(t);
  }
}
assert.equal(new Set(T.map(t=>t.join())).size, (2*K-2)*N+1);
const seen=new Set([o(-1).join()]), queue=[o(-1).join()];
for (const v of queue) for (const w of adj.get(v)) if (!seen.has(w)) {
  seen.add(w); queue.push(w);
}
assert.equal(seen.size,adj.size);
assert(T.every(t=>seen.has(t.join())));
const W=[...adj.values()].reduce((s,q)=>s+q.size,0)/2;
assert.equal(W,adj.size-1);
const best=T.map(()=>Infinity), used=T.map(()=>false);
best[0]=0;
let M=0, D=0;
for (let k=0; k<T.length; ++k) {
  let i=-1;
  for (let j=0; j<T.length; ++j) if (!used[j] && (i<0 || best[j]<best[i])) i=j;
  used[i]=true; M+=best[i];
  for (let j=0; j<T.length; ++j) if (!used[j]) {
    const l=dist(T[i],T[j]); D=Math.max(D,l); best[j]=Math.min(best[j],l);
  }
}
assert.equal(M, (6*K-2)*N);
assert.equal(W, (3*K+1)*N+1);
assert.equal(M+D, 2*W);
console.log({d,N,terminals:T.length,MST:M,SMT:W,diameter:D,
             strictCounterexample: (2*d-1)*W < d*M});
