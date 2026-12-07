// Bounded proof-plan acceptance oracle for #475; not a Lean proof.
// Run: node docs/network_formation_boundary_checks.js
function checkFormationBoundary() {
  const assert = (ok, msg) => { if (!ok) throw Error(msg); };
  const types = [[2,0],[0,2],[0,0],[2,-1],[-1,2],[-1,-1]];
  const counts = [];
  function pairs(n) {
    return Array.from({length:n},(_,i)=>Array.from({length:n-i-1},(_,k)=>[i,i+k+1])).flat();
  }
  function evaluate(n, w, b, es, g) {
    const p = b.slice();
    for(let k=0;k<es.length;k++) if(g & (1<<k)) {
      const [i,j]=es[k];
      p[i]+=w[i][j]; p[j]+=w[j][i];
    }
    return p;
  }
  function blocks(es, g, pay) {
    const p=pay[g];
    let result=0;
    for(let k=0;k<es.length;k++) {
      const [i,j]=es[k], q=pay[g^(1<<k)];
      const x=q[i]-p[i], y=q[j]-p[j];
      if(g&(1<<k) ? x>0||y>0 : x>=0&&y>=0&&(x>0||y>0)) result|=1<<k;
    }
    return result;
  }
  for(let n=0;n<=4;n++) {
    const es=pairs(n), N=1<<es.length, profiles=types.length**es.length;
    let graphCases=0, marginalChecks=0, stableCases=0;
    for(let code=0;code<profiles;code++) {
      let x=code, L=0,H=0;
      const w=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?17+i:0));
      const b=Array.from({length:n},(_,i)=>2*i-3);
      for(let k=0;k<es.length;k++) {
        const [i,j]=es[k], [a,c]=types[x%types.length]; x=Math.floor(x/types.length);
        w[i][j]=a;w[j][i]=c;
        if(a>=0&&c>=0){H|=1<<k;if(a+c>0)L|=1<<k;}
      }
      const pay=Array.from({length:N},(_,g)=>evaluate(n,w,b,es,g));
      for(let g=0;g<N;g++) {
        const actual=blocks(es,g,pay), expected=(L&~g)|(g&~H);
        assert(actual===expected,"blocking toggle set");
        if(actual===0)stableCases++;
        for(let k=0;k<es.length;k++){
          const [i,j]=es[k], added=pay[g|(1<<k)], removed=pay[g&~(1<<k)];
          assert(added[i]-removed[i]===w[i][j],"first marginal");
          assert(added[j]-removed[j]===w[j][i],"second marginal");
          marginalChecks+=2;
        }
        assert(blocks(es,(g&H)|L,pay)===0,"canonical stable projection");
        graphCases++;
      }
    }
    counts.push({n,profiles,graphCases,marginalChecks,stableCases});
  }
  // Relabel a four-agent economy in every possible way, including ties and nonzero diagonal.
  const n=4, es=pairs(n), N=1<<es.length;
  const w=[[7,2,0,-1],[0,9,2,1],[0,-1,11,0],[2,1,0,13]], b=[3,-2,4,5];
  const pay=Array.from({length:N},(_,g)=>evaluate(n,w,b,es,g));
  function permutations(xs) {
    return xs.length===0?[[]]:xs.flatMap((x,i)=>permutations(xs.filter((_,j)=>i!==j)).map(p=>[x,...p]));
  }
  let relabelCases=0;
  for(const p of permutations([0,1,2,3])) {
    const v=Array.from({length:n},()=>Array(n).fill(0)), c=Array(n).fill(0);
    for(let i=0;i<n;i++){c[p[i]]=b[i];for(let j=0;j<n;j++)v[p[i]][p[j]]=w[i][j];}
    const image=g=>es.reduce((h,[i,j],k)=>{
      if(!(g&(1<<k)))return h;
      const a=Math.min(p[i],p[j]),z=Math.max(p[i],p[j]);
      return h|(1<<es.findIndex(([u,v])=>u===a&&v===z));
    },0);
    const q=Array.from({length:N},(_,g)=>evaluate(n,v,c,es,g));
    for(let g=0;g<N;g++){
      const h=image(g);
      assert(pay[g].every((x,i)=>x===q[h][p[i]]),"payoff equivariance");
      assert(image(blocks(es,g,pay))===blocks(es,h,q),"blocking equivariance");
      relabelCases++;
    }
  }
  // Tie convention mutation: (2,0) is a block, (0,0) is not.
  const pair=pairs(2);
  const tiePay=Array.from({length:2},(_,g)=>evaluate(2,[[0,2],[0,0]],[0,0],pair,g));
  assert(blocks(pair,0,tiePay)===1,"one indifferent endpoint");
  const neutralPay=Array.from({length:2},(_,g)=>evaluate(2,[[0,0],[0,0]],[0,0],pair,g));
  assert(blocks(pair,0,neutralPay)===0,"both indifferent endpoints");
  return {types,counts,relabelCases};
}
console.log(JSON.stringify(checkFormationBoundary(), null, 2));
