// Bounded bilateral compensation regression oracle; not a Lean proof.
// Run: node docs/network_transfer_checks.js
function checkTransfers(){
  const assert=(x,msg)=>{if(!x)throw Error(msg)};
  const vals=[-2,-1,0,1,2],caps=[0,1,2],pairs=[[0,1],[0,2],[1,2]],graphs=[0,1,2,3,4,5,6,7];
  // integer endpoints, half-integer transfer grid, all quantities scaled by 2
  const options=(a,b,B)=>Array.from({length:4*B+1},(_,k)=>k-2*B).filter(t=>2*a-t>=0&&2*b+t>=0);
  const deficit=(a,b)=>Math.max(0,-a,-b);
  const repair=(a,b,B)=>a+b>=0&&deficit(a,b)<=B?(a<0?2*a:b<0?-2*b:0):0;
  let edgeChecks=0, profiles=0, graphCapCases=0, feasibleMinChecks=0, budgetChecks=0;
  for(const a of vals)for(const b of vals)for(const B of caps){
    const ts=options(a,b,B),m=deficit(a,b),t=repair(a,b,B);
    assert((ts.length>0)===(a+b>=0&&m<=B),"feasibility");
    assert((ts.some(q=>2*a-q>0||2*b+q>0))===(a+b>0&&m<=B),"strict consent");
    if(ts.length){assert(ts.includes(t)&&Math.abs(t)===Math.min(...ts.map(Math.abs)),"min transfer");assert(ts.filter(q=>Math.abs(q)===Math.abs(t)).length===1,"unique min");}
    assert(repair(b,a,B)===-t,"antisymmetry");
    edgeChecks++;
  }
  for(let k=0;k<vals.length**6;k++){
    let x=k;const ws=pairs.map(()=>{let a=vals[x%5];x=Math.floor(x/5);let b=vals[x%5];x=Math.floor(x/5);return [a,b]});
    const welfare=g=>ws.reduce((s,[a,b],i)=>s+((g>>i)&1)*(a+b),0);
    const opt=Math.max(...graphs.map(welfare));
    const Bstar=Math.max(0,...ws.filter(([a,b])=>a+b>0).map(([a,b])=>deficit(a,b)));
    const Mstar=ws.filter(([a,b])=>a+b>0).reduce((s,[a,b])=>s+deficit(a,b),0);
    for(const B of caps){
      const adjusted=ws.map(([a,b])=>{let t=repair(a,b,B);return [2*a-t,2*b+t]});
      const feasible=g=>ws.every(([a,b],i)=>!(g&(1<<i))||options(a,b,B).length>0);
      const capOpt=Math.max(...graphs.filter(feasible).map(welfare));
      assert(opt-capOpt===ws.reduce((s,[a,b])=>s+(a+b>0&&deficit(a,b)>B?a+b:0),0),"cap loss");
      assert((capOpt===opt)===(B>=Bstar),"minimum cap");
      for(const g of graphs){
        const stable=adjusted.every(([a,b],i)=>g&(1<<i)?a>=0&&b>=0:!(a>=0&&b>=0&&(a>0||b>0)));
        assert(stable===(feasible(g)&&welfare(g)===capOpt),"stable iff constrained efficient");
        if(feasible(g)&&welfare(g)===opt){
          const actual=ws.reduce((s,[a,b],i)=>s+((g>>i)&1)*Math.abs(repair(a,b,B)),0);
          const min=ws.reduce((s,[a,b],i)=>s+((g>>i)&1?Math.min(...options(a,b,B).map(Math.abs)):0),0);
          assert(actual===min&&actual>=2*Mstar,"graph min volume");feasibleMinChecks++;
        }
        graphCapCases++;
      }
      budgetChecks++;
    }
    profiles++;
  }
  // Three agents: endpoints of one candidate edge each lose 1, outsider gains 3.
  assert(-1-1+3>0&&options(-1,-1,2).length===0,"externality obstruction");
  return {edgeChecks,profiles,graphCapCases,feasibleMinChecks,budgetChecks};
}
console.log(JSON.stringify(checkTransfers(), null, 2));
