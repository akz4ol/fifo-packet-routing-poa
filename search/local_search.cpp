#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; mt19937 rng;
// edges sorted; returns arrivals (sorted) 
static void layer(const V&in,const V&e,V&out){ static V f; f.assign(e.size(),0); out.clear();
 for(int t:in){int b=-1,ba=1e9; for(size_t i=0;i<e.size();i++){int d=max(t,f[i])+e[i]; if(d<ba){ba=d;b=i;} if(f[i]<=t)break;} // first empty edge: later ones longer
  f[b]=max(t,f[b])+1; out.push_back(ba);} }
int m;
int evalC(const vector<V>&L,int T,int&n){int k=L[0].size(); n=0; for(int j=0;j<k;j++){int s=0;for(auto&l:L)s+=l[j]; if(s>T)return -1; n+=T+1-s;}
 V a,b; for(int t=1;(int)a.size()<n;t++)for(int j=0;j<k&&L[0][j]<=t&&(int)a.size()<n;j++)a.push_back(t);
 for(int i=1;i<m;i++){layer(a,L[i],b);swap(a,b);} return a.back();}
int main(int c,char**v){ m=atoi(v[1]);int T0=atoi(v[2]),T1=atoi(v[3]),K=atoi(v[4]);double secs=atof(v[5]);rng.seed(atoi(v[6]));
 for(int T=T0;T<=T1;T++){int best=0;vector<V>B;int bn=0;
  for(int k=1;k<=K;k++){ auto t0=chrono::steady_clock::now(); 
   while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs/K){
    vector<V>L(m,V(k,1)); int n; double cur=evalC(L,T,n); if(cur<0)break; double temp=1.0;
    for(int it=0;it<4000;it++){temp=1.0*(1-it/4000.)+0.02; auto N=L; int i=rng()%m,j=rng()%k,d=(rng()%2)?1:-1; int span=1+rng()%k; if(rng()%3==0)d*=1+rng()%3;
      for(int q=j;q<min(k,j+span);q++)N[i][q]=max(1,N[i][q]+d); if(rng()%3==0){int i2=rng()%m;for(int q=j;q<min(k,j+span);q++)N[i2][q]=max(1,N[i2][q]-d);}
      for(auto&l:N)sort(l.begin(),l.end()); int nn;double x=evalC(N,T,nn); if(x<0)continue; double sc=x+0.0*nn; if(sc>=cur||exp((sc-cur)/temp)*4294967296.0>rng()){L=N;cur=sc; if(x>best){best=x;B=L;bn=nn;}}}
   }}
  printf("T=%d C=%d ratio=%.4f n=%d 19C-27T=%d 3C-4T=%d |",T,best,best/(double)T,bn,19*best-27*T,3*best-4*T); for(auto&l:B){for(int x:l)printf(" %d",x);printf(" /");}puts("");fflush(stdout);} }
