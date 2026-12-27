// replays the two schedules on which rule 1 fails step-robustly. args: which(1|2) beta lam chunks kap h trace allsets
#include "pfluid.h"
int main(int c,char**v){int wh=atoi(v[1]);db b=atof(v[2]),lam=atof(v[3]);int ch=atoi(v[4]);db kap=atof(v[5]),h=atof(v[6]);int tr=c>7?atoi(v[7]):0;bool all=c>8&&atoi(v[8]);
 vector<Pl>p;vector<db>m;if(wh==1){m={.33894,.02217,.00499,.63390};p={{2,9,.0422},{2,1,.1213},{7,6,.3444}};}

 else if(wh==3){m={.32886,.16484,.34067,.16563};p={{2,6,.0001},{2,8,.2239},{7,8,.0001},{5,8,1.2}};}
 else if(wh==5){m={0.00495,0.29443,0.69567,0.00495};p={{0x4,0x4,0.2207},{0x4,0x8,0.0042},{0x4,0xd,0.0001},{0xc,0x1,0.0001},{0x1,0x3,0.1449},{0x4,0x8,0.0543},{0xa,0xb,0.0001}};}
 else if(wh==6){m={.04668,.01469,.00498,.93365};p={{0xc,6,.0477},{8,6,.1185},{8,4,.0978}};}
 else if(wh==4){m={.07895,.15482,.33067,.21669,.21888};p={{8,13,.0001},{2,1,.0885},{6,4,.0001},{4,2,.2920},{10,2,1.2}};}
 else{m={.02099,.24065,.04380,.00498,.68958};p={{1,0x1b,.0461},{3,1,.0115},{0xc,1,.0463},{9,4,.9594},{8,0x1c,.0194},{0xc,5,.0001},{0xe,9,.6389}};}
 St s;s.init(m.size(),b,m.data());if(getenv("RULE"))s.rule=atoi(getenv("RULE"));s.lam=lam;s.chunks=ch;s.kap=kap;s.allsets=all;if(c>9)s.clean=atof(v[9]);db ob=0,mS=0,wS=0;long k=0;int K=s.K;
 s.hook=[&](const St&z){db T[KM][KM],o[KM];int cn,se[KM];z.Tm(T);for(int i=0;i<K;i++){z.SD(i,T,o,cn,se);for(int x=0;x<cn;x++){db A=0,B=0;for(int q=0;q<K;q++)if(se[x]>>q&1){A+=z.m[q]*z.W[i][q];B+=z.m[q]*z.W[i][q]*(T[i][q]+T[q][i]);}if(A>=.02&&B/A>=.15&&B/A<=.8)ob=max(ob,o[x]);}
   for(int j=0;j<K;j++)if(z.m[j]*z.W[i][j]>=1e-3){db S=T[i][j]+T[j][i];if(S>mS)mS=S;if(S>1)wS=max(wS,z.m[j]*z.W[i][j]);}}
  if(tr&&k++%tr==0){printf("  lev");for(int i=0;i<K;i++)printf(" %.3f",z.level(i));for(int i=0;i<K;i++){z.SD(i,T,o,cn,se);printf(" |i%d",i);for(int x=0;x<cn;x++)printf(" %x:%.3f",se[x],o[x]);}puts("");printf("     W");for(int i=0;i<K;i++)for(int j=i;j<K;j++)printf(" %d%d:%.2f/S%.2f",i,j,z.W[i][j],T[i][j]+T[j][i]);puts("");}};
 s.stopSD=!getenv("FULL");for(size_t i=0;i<p.size();i++){if(i+1==p.size()&&getenv("LAST"))s.rule=atoi(getenv("LAST"));s.play(p[i].A,p[i].B,p[i].amt,h);} /* LAST: rule used for the final star */
 printf("sched %d beta %.4f lam %.0f ch %d kap %.4f h %.5f: clean %.2f obj %.4f, max S of open pair types (open mass>=1e-3) %.3f, largest open mass at a vertex with S>1: %.4f\n",wh,b,lam,ch,kap,h,s.clean,ob,mS,wS);}
