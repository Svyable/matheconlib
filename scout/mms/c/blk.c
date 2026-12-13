#include <stdint.h>
/* good: n*(1<<m) bytes; returns 1 if exists allocation (partition of all items) with each agent's bundle good.
   Items may not be dropped: every item must be allocated. */
static uint8_t P[1<<20];
int exists_alloc(const uint8_t*good,int n,int m){
  int M=1<<m; const uint8_t*g0=good,*g1=good+M,*g2=good+2*M,*g3=good+3*M;
  if(n==2){ for(int S=0;S<M;S++) if(g0[S]&&g1[(M-1)^S]) return 1; return 0;}
  /* P[U]= exists split of U into last two agents good */
  const uint8_t*a=(n==3)?g1:g2,*b=(n==3)?g2:g3;
  for(int U=0;U<M;U++){uint8_t ok=0; for(int S=U;;S=(S-1)&U){ if(a[S]&&b[U^S]){ok=1;break;} if(!S)break;} P[U]=ok;}
  if(n==3){ for(int S=0;S<M;S++) if(g0[S]&&P[(M-1)^S]) return 1; return 0;}
  for(int U=0;U<M;U++){ if(!P[(M-1)^U]) continue;
    for(int S=U;;S=(S-1)&U){ if(g0[S]&&g1[U^S]) return 1; if(!S)break;} }
  return 0;
}
