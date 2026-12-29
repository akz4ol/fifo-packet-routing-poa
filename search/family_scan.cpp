#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){int K=atoi(v[1]);int TM=atoi(v[2]); map<int,array<int,7>>best;
#pragma omp parallel for schedule(dynamic)
 for(int k=2;k<=K;k++){ map<int,array<int,7>>loc;
 for(int u2=max(1,k/3);u2<=k;u2++)for(int u3=max(1,k/5);u3<=u2;u3++){
  int L2=1,L3=1;
  for(int p=0;p<k*TM;p++){ int A=1+p/k,B=2+p/u2,C=3+p/u3; L2=max(L2,B-A);L3=max(L3,C-B);
   // only at first p of new C value
   if(p%u3)continue; ll n=p+1; int lo=3; // min T
   double t; auto cap=[&](int T){return (ll)u3*max(0,T-2)+(ll)(u2-u3)*max(0,T-1-L3)+(ll)(k-u2)*max(0,T-L2-L3);};
   int T=max(3,(int)(C*0.66)); while(cap(T)<n)T++; if(T>TM)break;
   int e=19*C-27*T; auto it=loc.find(T); if(it==loc.end()||it->second[0]<C)loc[T]={C,k,u2,u3,L2,L3,(int)n};
  }}
 #pragma omp critical
 for(auto&x:loc){auto it=best.find(x.first); if(it==best.end()||it->second[0]<x.second[0])best[x.first]=x.second;}
 }
 for(auto&x:best){auto&b=x.second;printf("T=%d C=%d %.5f ex=%d k=%d u=%d,%d L=%d,%d n=%d\n",x.first,b[0],b[0]/(double)x.first,19*b[0]-27*x.first,b[1],b[2],b[3],b[4],b[5],b[6]);}
}
