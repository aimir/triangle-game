s=open('reach3.cpp').read()
i=s.index("D nugoal(");j=s.index("D Theta(")
s=s[:i]+"""D Y0=.3,Y1=.7,NM=.85,TH=1; // target survival N(y): 1 up to Y0, linear down to NM at Y1, then constant
D N(D y){return y<=Y0?1:y>=Y1?NM:1-(1-NM)*(y-Y0)/(Y1-Y0);}
"""+s[j:]
i=s.index("struct Need");j=s.index("long shorts=0;")
s=s[:i]+s[j:]
i=s.index("bool av=");j=s.index("  v.h[min(H-1")
s=s[:i]+"""// B is used for C = credit spent so far.  V = max(U-C, Y) <= tgt.
  D F=1-s-t;const S*q[2]={&v,&u};D nn[2]={u.nu,v.nu},ss[2]={s,t},tt[2]={t,s},ff[2]={f_v,f_u},cc[2],ee[2],R[2],P[2],h[2],cr[2]={0,0};
  P[0]=max(0.,u.nu*v.U-O);P[1]=max(0.,v.nu*u.U-O);
  for(int z=0;z<2;z++){const S&x=*q[z];D y=x.y,a=x.U-x.Y;bool r1=a>x.B+1e-9;D V=r1?x.U-x.B:x.Y;
   if(r1||a<1e-9){cc[z]=ee[z]=1;R[z]=nn[z]*(1-y)+KP*(V-tgt(y))/b-ss[z];}
   else{cc[z]=min(1.,max(1-y+tt[z],1e-6));ee[z]=max(x.Y/x.U,1e-6);R[z]=(b*nn[z]*(1-y)+KP*(V-tgt(y))-P[z])/b-ss[z]*ff[z];P[z]=0;}
   D Nn=N(y);h[z]=x.nu>Nn-1e-9&&y>=Y0?x.U/(b*x.nu)*(nn[z]*(N(y)-N(y+.01))/.01+KP*max(0.,x.nu-Nn)):0;}
  auto gn=[&](){return max(0.,max((R[0]-cr[0]/b-ee[0]*h[0])/cc[0],(R[1]-cr[1]/b-ee[1]*h[1])/cc[1]));};
  D g=gn();if(g+h[0]+h[1]>F){ // spend credit, as little as needed
    D lo=0,hi=1,p0=TH*P[0],p1=TH*P[1];auto set=[&](D l){cr[0]=l*p0;cr[1]=l*p1;return gn()+h[0]+h[1]<=F;};
    if(set(1)){for(int k=0;k<18;k++){D m=(lo+hi)/2;if(set(m))hi=m;else lo=m;}set(hi);
      for(int z=0;z<2;z++){D gg=F-h[0]-h[1];cr[z]=min(cr[z],max(0.,b*(R[z]-ee[z]*h[z]-cc[z]*gg)));}g=gn();}
    else{ // not enough credit: scale the random claims down
      D h0=h[0],h1=h[1];lo=0;hi=1;auto st=[&](D l){h[0]=l*h0;h[1]=l*h1;return gn()+h[0]+h[1]<=F;};if(!st(0)){g=F;h[0]=h[1]=0;if(gn()>F+1e-6)shorts++;}else{for(int k=0;k<18;k++){D m=(lo+hi)/2;if(st(m))lo=m;else hi=m;}st(lo);g=gn();}}}
  D rest=F-g-h[0]-h[1];if(rest>0)g+=rest;D hv=h[0];
  D Pv=max(0.,u.nu*v.U-O);v.Y+=(-b*(g*cw(v,t)+hv*v.Y/v.U+s*f_v)-Pv)*dl;v.B+=cr[0]*dl;
"""+s[j:]
s=s.replace("bool step(","D cw(const S&v,D t){return v.U-v.Y>1e-6?min(1.,max(0.,1-v.y+t)):1;}\nbool step(")
s=s.replace("v.B=min(v.B,max(0.,v.U-v.Y));","")
s=s.replace("if(c>6)GOAL=atof(a[6]);if(c>7)USEB=atoi(a[7]);","")
s=s.replace('if(c>2)a0=atof(a[2]);if(c>3)AP=atof(a[3]);','if(c>2)Y0=atof(a[2]);if(c>3)Y1=atof(a[3]);if(c>6)NM=atof(a[6]);if(c>7)TH=atof(a[7]);')
s=s.replace('A=%.2f(1-y)^%.1f goal %.1f similar %d ct %.2f:','N=1..%.2f on [%.2f,%.2f] th %.2f ct %.2f:').replace("b,a0,AP,GOAL,USEB,ct,best","b,NM,Y0,Y1,TH,ct,best")
open('reach4.cpp','w').write(s)
