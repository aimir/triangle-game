#include "trunk_l.h"
// chk be s  a b lv  a b lv ... : pair rule, value on finer grids
int main(int c,char**v){db be=atof(v[1]);Tr T;T.s=atof(v[2]);for(int i=3;i+2<c;i+=3)T.g.push_back({atoi(v[i]),atoi(v[i+1]),atof(v[i+2])});vector<db>q;
 for(auto p:{pair<int,int>{20,320},{40,640},{60,960}}){Star R(p.first,p.second);printf("grid %d,%d: %.5f\n",p.first,p.second,optB(T,R,be,1,q));fflush(stdout);}Star R(30,480);evalB(T,q,R,be,1);}
