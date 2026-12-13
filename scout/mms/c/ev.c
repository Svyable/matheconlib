#include <stdint.h>
#include <stdlib.h>
#include <string.h>
/* n=4 agents, m<=16 items, integer values V[i*m+g].
   maxmin4: max over allocations of min_i v_i(A_i). */
static int m_, M_;
static int32_t *sum[4];
static uint8_t *P12,*P34;
static void sums(const int32_t*V,int m){
  int M=1<<m;
  for(int i=0;i<4;i++){ sum[i]=realloc(sum[i],sizeof(int32_t)*M); sum[i][0]=0;
    for(int s=1;s<M;s++){int low=__builtin_ctz(s); sum[i][s]=sum[i][s&(s-1)]+V[i*m+low];}}
}
static void pair(int a,int b,int th,uint8_t*P,int m){
  int M=1<<m;
  for(int U=0;U<M;U++){
    uint8_t ok=0;
    if(sum[a][U]>=th){ /* quick reject: need sum_a(S)>=th and sum_b(U\S)>=th */
      for(int S=U;;S=(S-1)&U){ if(sum[a][S]>=th && sum[b][U^S]>=th){ok=1;break;} if(S==0)break;}
    }
    P[U]=ok;
  }
}
static int feas(int th,int m){
  int M=1<<m;
  pair(0,1,th,P12,m); pair(2,3,th,P34,m);
  for(int U=0;U<M;U++) if(P12[U]&&P34[(M-1)^U]) return 1;
  return 0;
}
int maxmin4(const int32_t*V,int m,int hi){
  int M=1<<m; P12=realloc(P12,M); P34=realloc(P34,M);
  sums(V,m);
  int lo=0; /* feas(lo) true */
  while(lo<hi){int mid=(lo+hi+1)/2; if(feas(mid,m)) lo=mid; else hi=mid-1;}
  return lo;
}
/* MMS of agent with values v: 4 identical copies */
int mms4(const int32_t*v,int m,int hi){
  int32_t V[64]; for(int i=0;i<4;i++) memcpy(V+i*m,v,sizeof(int32_t)*m);
  return maxmin4(V,m,hi);
}
/* number of U witnessing feasibility at threshold th */
long countfeas(const int32_t*V,int m,int th){
  int M=1<<m; P12=realloc(P12,M); P34=realloc(P34,M);
  sums(V,m); pair(0,1,th,P12,m); pair(2,3,th,P34,m);
  long c=0; for(int U=0;U<M;U++) if(P12[U]&&P34[(M-1)^U]) c++;
  return c;
}
/* 3 agents */
static int feas3(int th,int m){
  int M=1<<m; pair(1,2,th,P34,m);
  for(int S=0;S<M;S++) if(sum[0][S]>=th && P34[(M-1)^S]) return 1;
  return 0;
}
int maxmin3(const int32_t*V,int m,int hi){
  int M=1<<m; P34=realloc(P34,M);
  int32_t W[64]; memcpy(W,V,sizeof(int32_t)*3*m); memcpy(W+3*m,V,sizeof(int32_t)*m);
  sums(W,m);
  int lo=0; while(lo<hi){int mid=(lo+hi+1)/2; if(feas3(mid,m)) lo=mid; else hi=mid-1;}
  return lo;
}
long countfeas3(const int32_t*V,int m,int th){
  int M=1<<m; P34=realloc(P34,M);
  int32_t W[64]; memcpy(W,V,sizeof(int32_t)*3*m); memcpy(W+3*m,V,sizeof(int32_t)*m);
  sums(W,m); pair(1,2,th,P34,m);
  long c=0; for(int S=0;S<M;S++) if(sum[0][S]>=th && P34[(M-1)^S]) c++;
  return c;
}
