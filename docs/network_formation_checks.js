// Standalone bounded regression oracle for issue #475; not a Lean proof.
// Run: node docs/network_formation_checks.js
function runChecks(values) {
  "use strict";
  const assert=(ok,label)=>{if(!ok)throw new Error(label)};
  const edges=[[0,1],[0,2],[1,2]], graphs=[0,1,2,3,4,5,6,7];
  const has=(g,k)=>Boolean(g&(1<<k));
  const pop=g=>edges.reduce((n,_,k)=>n+Number(has(g,k)),0);
  const total=u=>u.reduce((a,b)=>a+b,0);
  function moves(payoff,g) {
    const u=payoff(g);
    return edges.flatMap(([i,j],k)=>{
      const h=g^(1<<k),v=payoff(h),a=v[i]-u[i],b=v[j]-u[j];
      return (has(g,k)?a>0||b>0:a>=0&&b>=0&&(a>0||b>0))?[h]:[];
    });
  }
  let profiles=0,cases=0,transitions=0,terminalChecks=0,welfareChecks=0,incompatibleProfiles=0;
  for(let p=0;p<values.length**6;p++){
    let q=p;
    const w=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>i===j?11:0));
    for(const [i,j] of edges)for(const [a,b] of [[i,j],[j,i]]){w[a][b]=values[q%values.length];q=Math.floor(q/values.length);}
    const pay=g=>{
      const u=[-7,2,19];
      edges.forEach(([i,j],k)=>{if(has(g,k)){u[i]+=w[i][j];u[j]+=w[j][i];}});
      return u;
    };
    let L=0,H=0,P=0,Q=0,loss=0;
    edges.forEach(([i,j],k)=>{
      const a=w[i][j],b=w[j][i],s=a+b,t=1<<k;
      if(a>=0&&b>=0){H|=t;if(s>0)L|=t;}
      if(s>0){P|=t;if(a<0||b<0)loss+=s;}
      if(s>=0)Q|=t;
    });
    const D=g=>pop(L&~g)+pop(g&~H);
    const terminal=g=>(g&H)|L;
    const W=graphs.map(g=>total(pay(g))),opt=Math.max(...W);
    const stable=graphs.filter(g=>moves(pay,g).length===0);
    assert(stable.length>0,"existence");
    const compatible=(P&~H)===0;
    if(!compatible)incompatibleProfiles++;
    assert(stable.some(g=>W[g]===opt)===compatible,"compatibility");
    assert(stable.length===2**pop(H&~L),"stable count");
    assert((stable.length===1)===(L===H),"uniqueness");
    for(const g of graphs){
      const next=moves(pay,g),expected=(L&~g)===0&&(g&~H)===0;
      assert((next.length===0)===expected,"stability interval");
      assert(next.length===D(g),"number of blocking toggles");
      assert((W[g]===opt)===((P&~g)===0&&(g&~Q)===0),"welfare interval");
      if(expected)assert(opt-W[g]===loss,"exact loss");
      welfareChecks++;
      const reached=new Set();
      function visit(h,steps){
        const ns=moves(pay,h);
        if(!ns.length){assert(steps===D(g),"path length");reached.add(h);return;}
        for(const k of ns){assert(D(k)===D(h)-1,"termination");visit(k,steps+1);}
      }
      visit(g,0);
      assert(reached.size===1&&reached.has(terminal(g)),"confluence");
      assert(stable.every(h=>h===terminal(g)?pop(g^h)===D(g):pop(g^h)>D(g)),"unique nearest stable graph");
      terminalChecks++;
      for(const h of next){assert(terminal(g)===terminal(h),"terminal invariant");transitions++;}
      cases++;
    }
    profiles++;
  }
  // Exact rational units of 1/16: delta=1/2, cost=9/16.
  const connection=g=>{
    const d=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>i===j?0:Infinity));
    const deg=[0,0,0];
    edges.forEach(([i,j],k)=>{if(has(g,k)){d[i][j]=d[j][i]=1;deg[i]++;deg[j]++;}});
    for(let k=0;k<3;k++)for(let i=0;i<3;i++)for(let j=0;j<3;j++)d[i][j]=Math.min(d[i][j],d[i][k]+d[k][j]);
    return d.map((row,i)=>row.reduce((s,x,j)=>s+(i===j||!Number.isFinite(x)?0:16/2**x),0)-9*deg[i]);
  };
  const connectionW=graphs.map(g=>total(connection(g)));
  const expectedW=[0,-2,4,-6];
  graphs.forEach(g=>{assert(connectionW[g]===expectedW[pop(g)],"connections welfare");assert((moves(connection,g).length===0)===(g===0),"connections stability");});
  assert(graphs.filter(g=>connectionW[g]===Math.max(...connectionW)).every(g=>moves(connection,g).length>0),"connections inefficiency");
  const externality=g=>{
    const x=has(g,0),y=has(g,1),z=has(g,2);
    return [0,Number(x!==y)-2*Number(z),Number(x===y)-2*Number(z)];
  };
  assert(graphs.every(g=>moves(externality,g).length>0),"no general existence");
  return {values,profiles,cases,welfareChecks,incompatibleProfiles,transitions,terminalChecks,connectionWelfareUnitsOfOneSixteenth:connectionW,externalityGraphsChecked:graphs.length};
}
console.log(JSON.stringify([runChecks([-1,0,1]), runChecks([-2,-1,0,1,2])], null, 2));
