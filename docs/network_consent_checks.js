// Bounded strategic-consent regression oracle; not a Lean proof.
// Run: node docs/network_consent_checks.js
function checkConsent() {
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const edges=[[0,1],[0,2],[1,2]], targets=[[1,2],[0,2],[0,1]], graphs=[0,1,2,3,4,5,6,7];
  const profiles=Array.from({length:64},(_,x)=>x);
  const row=(p,i)=>(p>>(2*i))&3;
  const update=(p,i,a)=>(p&~(3<<(2*i)))|(a<<(2*i));
  const offers=(p,i,j)=>Boolean(row(p,i)&(1<<targets[i].indexOf(j)));
  const outcome=p=>edges.reduce((g,[i,j],k)=>g|((offers(p,i,j)&&offers(p,j,i)?1:0)<<k),0);
  const outcomes=profiles.map(outcome);
  const canonical=g=>edges.reduce((p,[i,j],k)=>g&(1<<k)?p|(1<<(2*i+targets[i].indexOf(j)))|(1<<(2*j+targets[j].indexOf(i))):p,0);
  const unilateral=profiles.map(p=>targets.map((_,i)=>[0,1,2,3].map(a=>outcomes[update(p,i,a)])));
  const bilateral=profiles.map(p=>edges.map(([i,j])=>Array.from({length:16},(_,k)=>outcomes[update(update(p,i,k&3),j,k>>2)])));
  const isNash=(U,p)=>unilateral[p].every((gs,i)=>gs.every(g=>U[g][i]<=U[outcomes[p]][i]));
  const pairBlock=(U,p)=>edges.some(([i,j],k)=>bilateral[p][k].some(g=>{const a=U[g][i]-U[outcomes[p]][i],b=U[g][j]-U[outcomes[p]][j];return a>=0&&b>=0&&(a>0||b>0)}));
  const stable=(U,g)=>edges.every(([i,j],k)=>{const h=g^(1<<k),a=U[h][i]-U[g][i],b=U[h][j]-U[g][j];return g&(1<<k)?a<=0&&b<=0:!(a>=0&&b>=0&&(a>0||b>0))});
  const multiDelete=(U,g)=>[0,1,2].every(i=>graphs.every(h=>{
    const removed=g^h;
    return (h&~g)!==0||edges.some(([a,b],k)=>(removed&(1<<k))&&a!==i&&b!==i)||U[h][i]<=U[g][i];
  }));
  const domain=[-1,0,1,2];
  let profileCases=0,weightCases=0,nashCases=0,refinedCases=0,dominantCases=0,strictGapCases=0;
  for(let n=0;n<domain.length**6;n++){
    let q=n;const w=Array.from({length:3},()=>[0,0,0]);
    for(const [i,j] of edges)for(const [a,b] of [[i,j],[j,i]]){w[a][b]=domain[q%domain.length];q=Math.floor(q/domain.length)}
    const U=graphs.map(g=>{const u=[-7,2,19];edges.forEach(([i,j],k)=>{if(g&(1<<k)){u[i]+=w[i][j];u[j]+=w[j][i]}});return u});
    let L=0,H=0,S=0;
    edges.forEach(([i,j],k)=>{const a=w[i][j],b=w[j][i];if(a>=0&&b>=0){H|=1<<k;if(a+b>0)L|=1<<k;if(a>0&&b>0)S|=1<<k}});
    const nashGraphs=new Set(),refinedGraphs=new Set(),dominantGraphs=new Set();
    const dom=targets.map((_,i)=>[0,1,2,3].map(a=>profiles.every(p=>unilateral[p][i].every(g=>U[unilateral[p][i][a]][i]>=U[g][i]))));
    for(const p of profiles){
      const g=outcomes[p],ne=isNash(U,p),d=dom.every((rs,i)=>rs[row(p,i)]),ps=stable(U,g);
      if(ne){nashCases++;nashGraphs.add(g)}
      if(ne&&!pairBlock(U,p)){refinedCases++;refinedGraphs.add(g)}
      assert((ne&&!pairBlock(U,p))===(ne&&ps),"two-agent refinement");
      if(d){dominantCases++;dominantGraphs.add(g);assert(ne,"dominant implies Nash")}
      if(ne&&!ps)strictGapCases++;
      profileCases++;
    }
    for(const g of graphs){
      assert(nashGraphs.has(g)===((g&~H)===0),"Nash image");
      assert(refinedGraphs.has(g)===((L&~g)===0&&(g&~H)===0),"pair-refined image");
      assert(dominantGraphs.has(g)===((S&~g)===0&&(g&~H)===0),"dominant image");
      assert(isNash(U,canonical(g))===multiDelete(U,g),"canonical/multidelete additive");
    }
    weightCases++;
  }
  // Nonadditive payoffs: center wants both links cut jointly, but not either alone.
  const U=graphs.map(g=>{const n=Number(Boolean(g&1))+Number(Boolean(g&2));return [n===0?1:n===1?-1:0,Number(Boolean(g&1))-Number(Boolean(g&4)),Number(Boolean(g&2))-Number(Boolean(g&4))]});
  assert(stable(U,3),"star stable");assert(!profiles.some(p=>outcomes[p]===3&&isNash(U,p)),"star not Nash implementable");
  for(const g of graphs)assert(isNash(U,canonical(g))===multiDelete(U,g)&&profiles.some(p=>outcomes[p]===g&&isNash(U,p))===multiDelete(U,g),"general bridge");
  // Three-cycle gains: each agent gets +2 from successor, -1 from predecessor.
  const cyc=graphs.map(g=>{const u=[0,0,0];edges.forEach(([i,j],k)=>{if(g&(1<<k)){const a=(i+1)%3===j?i:j,b=a===i?j:i;u[a]+=2;u[b]-=1}});return u});
  assert(stable(cyc,0)&&isNash(cyc,0)&&!pairBlock(cyc,0),"pair refinement empty");
  assert(cyc[7].every((x,i)=>x>cyc[0][i]),"three-player coalition gains");
  return {domain,weightCases,profileCases,nashCases,refinedCases,dominantCases,strictGapCases,nonadditiveGraphs:8,coalitionCounterexample:cyc[7]};
}
console.log(JSON.stringify(checkConsent(), null, 2));
