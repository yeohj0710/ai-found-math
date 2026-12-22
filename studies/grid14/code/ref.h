int improve(const Perm& p, int target, int& G) {
 constexpr int W=256;
 int y[16384]={},bag[220],N=0,z[14]={};
 auto change=[&](int m,int amount){
    if(!y[m]){check(amount>0&&N<220&&monotone(p,m));bag[N++]=m;}
    y[m]+=amount;check(y[m]>=0);
    for(int v=m;v;v&=v-1)z[least[v]]+=amount;
 };
 for(int i=0;i<14;i++)change(1<<i,W);
 for(int step=0;step<200;step++){
    I lower=16;
    for(int v:z)lower=lower*v/W;
    if(lower>=I(target)*16)return step+1;
    int g[14];I best=0,up[14],dn[14];
    for(int i=0;i<14;i++){
       check(z[i]>0);g[i]=10000000/z[i];
       I a=0,b=0;
       for(int j=0;j<i;j++){
          if(p[j]<p[i])a=max(a,up[j]);else b=max(b,dn[j]);
       }
       I v=I(g[i])*16384+(1<<i);
       up[i]=a+v;dn[i]=b+v;
       best=max({best,up[i],dn[i]});
    }
    int add=best&full,sub=0,cheapest=200000000;
    for(int i=0;i<N;i++){
       int m=bag[i],cost=0;
       for(int v=m;v;v&=v-1)cost+=g[least[v]];
       if(cost<cheapest)cheapest=cost,sub=m;
    }
    if(sub==add)break;
    int lo=0,hi=y[sub];
    while(lo<hi){
       int mid=(lo+hi)/2;
       int slope=0;
       for(int x=add^sub;x;x&=x-1){
          int i=least[x];
          if((1<<i)&add)slope+=10000000/(2*(z[i]+mid)+1);
          else slope-=10000000/(2*(z[i]-mid)-1);
       }
       if(slope>0)lo=mid+1;else hi=mid;
    }
    if(lo==0)break;
    change(sub,-lo);change(add,lo);
    if(!y[sub])for(int i=0;i<N;i++)if(bag[i]==sub){bag[i]=bag[--N];break;}
 }
 G=0;for(int i=0;i<14;i++)if(z[i]<W*15/4)G|=1<<i;
 return 0;
}

// Integer dual refinement. The greedy choices do not affect soundness.
int refine(const Perm& p, int target) {
 constexpr int W=1024;
 int y[16384]={},bag[3020],N=0,z[14]={};
 auto change=[&](int m,int amount){
    if(!y[m]){check(amount>0&&N<3020&&monotone(p,m));bag[N++]=m;}
    y[m]+=amount;check(y[m]>=0);
    for(int v=m;v;v&=v-1)z[least[v]]+=amount;
 };
 for(int i=0;i<14;i++)change(1<<i,W);
 for(int step=0;step<3000;step++){
    I lower=16;
    for(int v:z)lower=lower*v/W;
    if(lower>=I(target)*16)return step+1;
    int g[14];I best=0,up[14],dn[14];
    for(int i=0;i<14;i++){
       check(z[i]>0);g[i]=100000000/z[i];
       I a=0,b=0;
       for(int j=0;j<i;j++){
          if(p[j]<p[i])a=max(a,up[j]);else b=max(b,dn[j]);
       }
       I v=I(g[i])*16384+(1<<i);
       up[i]=a+v;dn[i]=b+v;
       best=max({best,up[i],dn[i]});
    }
    int add=best&full,sub=0,cheapest=2000000000;
    for(int i=0;i<N;i++){
       int m=bag[i],cost=0;
       for(int v=m;v;v&=v-1)cost+=g[least[v]];
       if(cost<cheapest)cheapest=cost,sub=m;
    }
    if(sub==add)break;
    int lo=0,hi=y[sub];
    while(lo<hi){
       int mid=(lo+hi)/2;
       int slope=0;
       for(int x=add^sub;x;x&=x-1){
          int i=least[x];
          if((1<<i)&add)slope+=100000000/(2*(z[i]+mid)+1);
          else slope-=100000000/(2*(z[i]-mid)-1);
       }
       if(slope>0)lo=mid+1;else hi=mid;
    }
    if(lo==0)break;
    change(sub,-lo);change(add,lo);
    if(!y[sub])for(int i=0;i<N;i++)if(bag[i]==sub){bag[i]=bag[--N];break;}
 }
 return 0;
}

