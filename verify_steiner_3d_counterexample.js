// node check-steiner.js
const U = [[1,0],[-1,0],[0,1],[0,-1]];
const key = p => p.join(',');
const add = (a,b) => a.map((v,i) => v+b[i]);
const mul = (a,k) => a.map(v => k*v);
const dist = (a,b) => a.reduce((s,v,i) => s+Math.abs(v-b[i]),0);
function audit(N) {
  const T=[], E=[];
  const arm = (x,u,k) => {
    for(let i=0;i<k;i++) E.push([[x,...mul(u,i)],[x,...mul(u,i+1)]]);
    return [x,...mul(u,k)];
  };
  for(let x=-1;x<4*N-1;x++) E.push([[x,0,0],[x+1,0,0]]);
  T.push(arm(-1,U[1],1));
  for(let j=0;j<N;j++){
    const x=4*j, [a,b,c,h]=[0,1,2,3].map(i=>U[(j+i)%4]);
    T.push(arm(x,c,2),arm(x,h,2),arm(x+1,a,1),arm(x+3,c,1),arm(x+2,b,2));
    const tip=[x+2,...add(b,h)];
    T.push(tip);
    E.push([[x+2,...b],tip]);
  }
  const A=new Map();
  for(const [p,q] of E) {
    const u=key(p),v=key(q);
    if(dist(p,q)!==1 || A.get(u)?.includes(v)) throw Error('invalid host edge');
    if(!A.has(u)) A.set(u,[]);
    if(!A.has(v)) A.set(v,[]);
    A.get(u).push(v); A.get(v).push(u);
  }
  const queue=[key(E[0][0])], seen=new Set(queue);
  for(let i=0;i<queue.length;i++) for(const v of A.get(queue[i]))
    if(!seen.has(v)) {seen.add(v);queue.push(v);}
  if(seen.size!==A.size || E.length!==seen.size-1 ||
    T.some(p=>!seen.has(key(p))) || new Set(T.map(key)).size!==T.length)
    throw Error('invalid host tree');
  const pairs=[];
  for(let i=0;i<T.length;i++) for(let j=0;j<i;j++) pairs.push([dist(T[i],T[j]),i,j]);
  pairs.sort((a,b)=>a[0]-b[0]);
  const F=T.map((_,i)=>i), find=i=>F[i]===i?i:find(F[i]);
  let mst=0, short=0;
  for(const [w,i,j] of pairs) {
    if(w===2) short++;
    const p=find(i),q=find(j);
    if(p!==q) {F[p]=q;mst+=w;}
  }
  return {terminals:T.length,host:E.length,distance2Pairs:short,mst,gap:3*mst-5*E.length};
}
const r=audit(6);
if(r.terminals!==37 || r.host!==79 || r.distance2Pairs!==6 || r.mst!==132 || r.gap!==1)
  throw Error(JSON.stringify(r));
console.log(r);
