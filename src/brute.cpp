// Independent check: plain minimax, no relevance sets, no dead-edge normalisation.
// Memo on min over all n! relabelings (precomputed edge permutations). Practical for n<=7.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
int n,q,E,id[8][8],eu[32],ev[32]; vector<vector<unsigned char>> P; vector<u32> tri; bool bank;
unordered_map<u64,char> TT;
// cheap symmetric key: canonical via degree-sorted permutations only
u64 canon(u32 M,u32 B){ // sort vertices by invariant, permute only inside ties
  array<int,8> inv; u32 am[8]={0},ab[8]={0}; for(int e=0;e<E;e++){if(M>>e&1){am[eu[e]]|=1u<<ev[e];am[ev[e]]|=1u<<eu[e];}if(B>>e&1){ab[eu[e]]|=1u<<ev[e];ab[ev[e]]|=1u<<eu[e];}}
  for(int i=0;i<n;i++){int s=0;for(int j=0;j<n;j++)if(am[i]>>j&1)s+=1+8*__builtin_popcount(am[j]);inv[i]=(__builtin_popcount(am[i])*8+__builtin_popcount(ab[i]))*1024+s;}
  vector<int> o(n);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int a,int b){return inv[a]<inv[b];});
  u64 best=~0ull; function<void(int)> rec=[&](int s){ if(s>=n){u32 m=0,b=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int e=id[i][j];if(am[o[i]]>>o[j]&1)m|=1u<<e;if(ab[o[i]]>>o[j]&1)b|=1u<<e;}best=min(best,((u64)m<<32)|b);return;}
    int t=s;while(t<n&&inv[o[t]]==inv[o[s]])t++; sort(o.begin()+s,o.begin()+t); do rec(t); while(next_permutation(o.begin()+s,o.begin()+t));};
  rec(0);return best;}
bool mwin(u32 M,u32 B);
bool ballall(u32 M,u32 B,int k,int from){ if(k==0||((M|B)==(1u<<E)-1))return mwin(M,B);
  bool any=false; for(int e=from;e<E;e++)if(!((M|B)>>e&1)){any=true;if(!ballall(M,B|1u<<e,k-1,e+1))return false;} if(!any) return true; return true;}
bool mwin(u32 M,u32 B){ if((M|B)==(1u<<E)-1)return false; u64 k=canon(M,B);auto it=TT.find(k);if(it!=TT.end())return it->second;
  bool r=false; for(int e=0;e<E&&!r;e++)if(!((M|B)>>e&1)){u32 M2=M|1u<<e;bool w=false;for(u32 t:tri)if((t&M2)==t)w=true;
      if(w){r=true;break;} int fr=E-__builtin_popcount(M2|B); if(fr<=q)continue; if(ballall(M2,B,q,0))r=true;}
  TT[k]=r;return r;}
int main(int c,char**v){n=atoi(v[1]);q=atoi(v[2]);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){id[i][j]=id[j][i]=E;eu[E]=i;ev[E]=j;E++;}
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)tri.push_back(1u<<id[i][j]|1u<<id[j][k]|1u<<id[i][k]);
 bool w=mwin(0,0);printf("BRUTE n=%d q=%d: %s states=%zu\n",n,q,w?"MAKER":"BREAKER",TT.size());}
