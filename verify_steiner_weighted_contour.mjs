import assert from "node:assert/strict";

const centers = [[0,0,0],[0,0,10],[-5,0,0],[0,0,-8],[11,0,10]];
const radii = [2,8,3,6,3];
const dirs = [[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]];
const pos = centers.map(p => [...p]);
const adj = pos.map(() => []);
const lookup = new Map();
const labelNodes = [];
const label = new Map();
const link = (i,j) => { adj[i].push(j); adj[j].push(i); };
for (let i=0; i<centers.length; i++) for (const d of dirs) {
  const tip = centers[i].map((v,k) => v + radii[i]*d[k]);
  const key = tip.join(",");
  let j = lookup.get(key);
  if (j === undefined) {
    j = pos.length; pos.push(tip); adj.push([]);
    lookup.set(key,j); labelNodes.push(j);
  }
  link(i,j);
}
const D = labelNodes.map(i => labelNodes.map(j =>
  pos[i].reduce((s,x,k) => s + Math.abs(x-pos[j][k]),0)));
for (let i=0; i<labelNodes.length; i++) {
  const j = labelNodes[i];
  if (adj[j].length > 1) {
    const k = pos.length; pos.push(pos[j]); adj.push([]);
    link(j,k); labelNodes[i] = k;  // exactly one visit of a shared terminal
  }
  label.set(labelNodes[i],i);
}
const n = labelNodes.length;
assert.equal(n,26);
assert.equal(pos.length,35);
assert.equal(adj.reduce((s,a) => s+a.length,0)/2,pos.length-1);
const host = 6*radii.reduce((a,b)=>a+b,0);
function solve(v,parent) {
  if (label.has(v)) {
    const a=label.get(v); return [[a,a,0,Infinity]];
  }
  const B=adj[v].filter(w=>w!==parent).map(w=>solve(w,v));
  const full=(1<<B.length)-1;
  const table=Array.from({length:full+1},()=>new Map());
  function put(S,a,b,x,y) {
    const key=a*n+b;
    const q=table[S].get(key)||[a,b,Infinity,Infinity];
    q[2]=Math.min(q[2],x); q[3]=Math.min(q[3],y);
    table[S].set(key,q);
  }
  for (let i=0;i<B.length;i++)
    for (const row of B[i]) put(1<<i,...row);
  for (let S=1;S<=full;S++) for(let i=0;i<B.length;i++) if(!(S>>i&1))
    for (const [a,b,x,y] of table[S].values()) for (const [c,d,z,w] of B[i]) {
      const e=D[b][c];
      put(S|1<<i,a,d,x+e+z,Math.min(y+e+z,x+e+w,x+z));
    }
  return [...table[full].values()];
}
const top = solve(adj[labelNodes[0]][0],labelNodes[0]);
const contour=Math.min(...top.map(([a,b,x,y])=>
  Math.min(y+D[0][a]+D[b][0],x+D[0][a],x+D[b][0])));
const used=new Set([0]);
let mst=0;
while(used.size<n) {
  let next=-1, d=Infinity;
  for(const i of used)for(let j=0;j<n;j++)if(!used.has(j)&&D[i][j]<d){
    next=j;d=D[i][j];
  }
  mst+=d;used.add(next);
}
assert.deepEqual({host,contour,mst},{host:132,contour:222,mst:208});
console.log({terminals:n,host,target:5*host/3,contour,mst});
