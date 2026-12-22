// C++17, self-contained integer verifier. Run with no arguments.
// Every representative gets a certificate. An unresolved permutation is an error.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using namespace std;
using I=uint64_t;
using Perm=array<int,13>;
constexpr int full=8191;
constexpr int score[]={30000,6931,4055,2877,2231,1823,1542,1335,1178,1054,953,870,800,741,690,645,606,572,541,513,488,465,445,426,408,392,377,364,351,339,328,317,308,299,290,282,274,267,260,253,247,241,235,230,225,220,215,211,206,202,198,194,190,187,183,180,177,174,171,168};
I threshold[61];
int least[8192],bits[8192];
void check(bool b){if(!b)throw runtime_error("invalid certificate");}
void init(){
 for(int i=1;i<=full;i++){
    least[i]=(i&1)?0:1+least[i/2];bits[i]=1+bits[i&(i-1)];
 }
 // ceil(33120000 * (k/13)^13) by long division. D=13^13.
 constexpr I D=302875106592253ULL;
 for(I k=1;k<=60;k++){
   I q=0,r=33120000;
   for(int j=0;j<13;j++){q=q*k+(r*k)/D;r=r*k%D;}
   threshold[k]=q+(r!=0);
 }
}
// All eight symmetries of the permutation plot. Return the orbit size at its minimum.
int representative(const Perm& p){
 if(p[0]>6 || p[0]>p[12] || p[0]>12-p[12])return 0;
 Perm inv;for(int i=0;i<13;i++)inv[p[i]]=i;
 int equal=0;
 for(int flip=0;flip<8;flip++){
   const auto &a=(flip&4)?inv:p;
   for(int i=0;i<13;i++){
     int z=a[(flip&1)?12-i:i];
     if(flip&2)z=12-z;
     if(z<p[i])return 0;
     if(z>p[i])break;
     if(i==12)equal++;
   }
 }
 check(equal>0 && 8%equal==0);
 return 8/equal;
}
// Validate every actual chain without trusting the search heuristic.
bool monotone(const Perm& p,int mask){
 int last=-1,dir=0;
 for(;mask;mask&=mask-1){
   int v=p[least[mask]];
   if(last>=0){int s=v>last?1:-1;if(dir&&s!=dir)return false;dir=s;}
   last=v;
 }
 return true;
}
// Each selected chain contributes one copy of its inequality.
// Scores are only a search heuristic. The proof uses the recomputed counts.
int weighted(const Perm& p){
 int count[13]={},inc[13],dec[13];
 for(int k=1;k<=60;k++){
   int best=0;
   for(int i=0;i<13;i++){
     int a=0,b=0;
     for(int j=0;j<i;j++){
       if(p[j]<p[i])a=max(a,inc[j]);else b=max(b,dec[j]);
     }
     int extra=8192*score[count[i]]+(1<<i);
     inc[i]=a+extra;dec[i]=b+extra;
     best=max(best,max(inc[i],dec[i]));
   }
   int mask=best&full;
   check(mask && bits[mask]<=4 && monotone(p,mask));
   for(int x=mask;x;x&=x-1)count[least[x]]++;
   I product=1;
   for(int v:count)product*=v;
   if(product>=threshold[k])return k;
 }
 return 0;
}

// Integer dual refinement. The greedy choices do not affect soundness.
int improve(const Perm& p, int target) {
 constexpr int W=256;
 int y[8192]={},bag[220],N=0,z[13]={};
 auto change=[&](int m,int amount){
    if(!y[m]){check(amount>0&&N<220&&monotone(p,m));bag[N++]=m;}
    y[m]+=amount;check(y[m]>=0);
    for(int v=m;v;v&=v-1)z[least[v]]+=amount;
 };
 for(int i=0;i<13;i++)change(1<<i,W);
 for(int step=0;step<200;step++){
    I lower=32;
    for(int v:z)lower=lower*v/W;
    if(lower>=I(target)*32)return step+1;
    int g[13];I best=0,up[13],dn[13];
    for(int i=0;i<13;i++){
       check(z[i]>0);g[i]=10000000/z[i];
       I a=0,b=0;
       for(int j=0;j<i;j++){
          if(p[j]<p[i])a=max(a,up[j]);else b=max(b,dn[j]);
       }
       I v=I(g[i])*8192+(1<<i);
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
 return 0;
}

// Integer dual refinement. The greedy choices do not affect soundness.
int refine(const Perm& p, int target) {
 constexpr int W=1024;
 int y[8192]={},bag[3020],N=0,z[13]={};
 auto change=[&](int m,int amount){
    if(!y[m]){check(amount>0&&N<3020&&monotone(p,m));bag[N++]=m;}
    y[m]+=amount;check(y[m]>=0);
    for(int v=m;v;v&=v-1)z[least[v]]+=amount;
 };
 for(int i=0;i<13;i++)change(1<<i,W);
 for(int step=0;step<3000;step++){
    I lower=32;
    for(int v:z)lower=lower*v/W;
    if(lower>=I(target)*32)return step+1;
    int g[13];I best=0,up[13],dn[13];
    for(int i=0;i<13;i++){
       check(z[i]>0);g[i]=100000000/z[i];
       I a=0,b=0;
       for(int j=0;j<i;j++){
          if(p[j]<p[i])a=max(a,up[j]);else b=max(b,dn[j]);
       }
       I v=I(g[i])*8192+(1<<i);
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

// Represent classes as masks. B has three positions, E four, F two.
bool covers(const Perm& p,int B,int E,int F){
 int T[3][12],sizes[3]={},j=0;
 for(int bb=B;bb;bb&=bb-1,j++){
   for(int ff=F;ff;ff&=ff-1)for(int ee=E;ee;ee=(ee-1)&E){
     if(bits[ee]!=2)continue;
     int u=ee|(ff&-ff);
     if(monotone(p,u|(bb&-bb)))T[j][sizes[j]++]=u;
   }
   if(!sizes[j])return false;
 }
 int masks[6]={};
 auto search=[&](auto self,int n,int offset)->bool{
    if(n==6){
       for(int u=E|F;u;u&=u-1){
          int cnt=0;for(int m:masks)if(m&(u&-u))cnt++;
          if(cnt!=3)return false;
       }
       return true;
    }
    for(int i=offset;i<sizes[n/2];i++){
       masks[n]=T[n/2][i];
       if(self(self,n+1,n%2?0:i))return true;
    }
    return false;
 };
 return search(search,0,0);
}
bool sharp(const Perm& p){
 int neighbors[13][13]={};
 for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)
    for(int k=0;k<13;k++)if(k!=i&&k!=j&&monotone(p,(1<<i)|(1<<j)|(1<<k)))
       neighbors[i][j]|=1<<k,neighbors[j][i]|=1<<k;
 for(int i=0;i<13;i++)for(int j=0;j<13;j++){
    int D=1<<i,A=1<<j,N=neighbors[i][j];
    for(int u=N;u;u&=u-1)for(int v=u&(u-1);v;v&=v-1){
       int C=(u&-u)|(v&-v);
       int R=full^(D|A|C);
       for(int xx=R;xx;xx&=xx-1)for(int yy=neighbors[i][least[xx]]&(xx&(xx-1));yy;yy&=yy-1){
          int F=(xx&-xx)|(yy&-yy),S=R^F;
          for(int B=S;B;B=(B-1)&S){
             if(bits[B]!=3||!monotone(p,A|B))continue;
             int E=S^B;
             for(int a=E&(E-1);a;a&=a-1){
                int pair=(E&-E)|(a&-a);
                if(monotone(p,C|pair)&&monotone(p,C|(E^pair))&&covers(p,B,E,F))return true;
             }
          }
       }
    }
 }
 return false;
}

bool sym(const Perm& p){
 Perm inv;for(int i=0;i<13;i++)inv[p[i]]=i;
 for(int f=0;f<8;f++){
    Perm q;
    for(int i=0;i<13;i++){
       q[i]=((f&4)?inv:p)[(f&1)?12-i:i];
       if(f&2)q[i]=12-q[i];
    }
    if(refine(q,32735000))return true;
 }
 return false;
}
I leaves=0,counts[20]={},reps=0,cases[4]={},totals[4]={};
void dfs(Perm p,int n,Perm u,Perm d){
 if(n==13){
   leaves++;
   int sz=representative(p);if(!sz)return;
   reps+=sz;
   int k=weighted(p)?0:improve(p,32735000)?1:sharp(p)?2:sym(p)?3:4;
   check(k<4);
   cases[k]++;totals[k]+=sz;
   return;
 }
 for(int v=0;v<=n;v++){
    Perm q=p;
    int up=0,dn=0;
    for(int i=0;i<n;i++){
        if(p[i]>=v)q[i]++;
        if(q[i]<v)up=max(up,u[i]);else dn=max(dn,d[i]);
    }
    if(up==4||dn==4){counts[n+1]++;continue;}
    q[n]=v;u[n]=up+1;d[n]=dn+1;dfs(q,n+1,u,d);
 }
}
int main(){
 init();Perm p={};dfs(p,0,p,p);
 I sum=leaves,fac=1;
 for(int i=13;i>0;i--){sum+=fac*counts[i];fac*=i;}

 check(sum==6227020800ULL && sum==fac && leaves==reps);
 cout<<"Avoiding five: "<<leaves<<"\n";
 for(int k=0;k<4;k++)cout<<k<<" "<<cases[k]<<" "<<totals[k]<<"\n";
 cout<<"PASS "<<sum<<" permutations, zero unresolved.\n";
 return 0;
}
