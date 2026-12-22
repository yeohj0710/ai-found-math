// Branch over directions, search for short certificates. Numerical LP is not trusted.
#include <cmath>
#include <new>
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <cassert>
#include <vector>
using namespace std;
constexpr int n=8,N=25,M=200,B=1<<25;
using A=array<int,n>;
struct LP{
 double a[M][N+1]={};int count=0,row[M],col[N],it=0;
 LP(){for(int j=0;j<N;j++)col[j]=j;a[M-1][N-1]=-1;}
 double* add(double rhs=0){
   row[count]=N+count;
   a[count][N]=rhs+7e-14*(1.+((count*237)%113)/113.);
   return a[count++];
 }
 bool solve(){
  for(;it<500;it++){
   int h=-1,j=-1;
   for(int i=0;i<count;i++)if(a[i][N]<-2.e-12&&(h<0||a[i][N]<a[h][N]))h=i;
   if(h>=0){
    for(int i=0;i<N;i++)if(a[h][i]<-5e-13&&(j<0||a[M-1][i]*a[h][j]>a[M-1][j]*a[h][i]))j=i;
    if(j==-1)return false;
   }else{

   for(int i=0;i<N;i++)if(a[M-1][i]<-5e-13&&(j<0||a[M-1][i]<a[M-1][j]))j=i;
   if(j==-1)return true;

   for(int i=0;i<count;i++)if(a[i][j]>5e-13&&(h<0||a[i][N]*a[h][j]<a[h][N]*a[i][j]))h=i;
   if(h<0)return false;
   }
   double piv=1/a[h][j];a[h][j]=1;
   for(int k=0;k<=N;k++)a[h][k]*=piv;
   for(int i=0;i<=count;i++){
    double*t=a[i==count?M-1:i];if(t==a[h])continue;
    double d=t[j];t[j]=0;
    if(d)for(int k=0;k<=N;k++)t[k]-=d*a[h][k];
   }
   swap(row[h],col[j]);
  }return false;
 }
 void cut(double *r){
   double p=1;for(int j=0;j<n;j++)p*=r[j];
   p=pow(p,1./n)/n;
   double f[N]={};for(int j=0;j<n;j++)f[j]=-p/r[j];f[N-1]=1;
   double*t=add();
   for(int j=0;j<N;j++)if(col[j]<N)t[j]+=f[col[j]];
   for(int i=0;i<count-1;i++)if(row[i]<N){
    double d=f[row[i]];for(int j=0;j<=N;j++)t[j]-=d*a[i][j];
   }
 }
};
struct Edge{int i,j,s,l=0,h=B;};
struct Tree{array<Edge,28> e;};
double norm(double x){return sqrt(x*x+(1-x)*(1-x));}
double goal=0.00000090309640;
int calls=0,leaves=0,depth=0;
FILE *out;
bool certify(double *w,Tree &t){
 double f[16]={},c[8]={},g=0;
 for(int k=0;k<28;k++){
   auto [i,j,s,l,h]=t.e[k];double x=double(l)/B,y=double(h)/B;
   double v=(norm(y)-norm(x))/(y-x),a=norm(x)-x*v,b=a+v;
   double W=w[3*k],D=W*a-x*w[3*k+1]+y*w[3*k+2],E=s*(W*b+(1-x)*w[3*k+1]-(1-y)*w[3*k+2]);
   c[i]+=W;c[j]+=W;
   f[i]-=D;f[j]+=D;f[i+8]-=E;f[j+8]+=E;
 }
 for(int i=0;i<16;i++){g+=abs(f[i])/16;c[i%8]+=abs(f[i]);}
 double upper=1;for(double a:c){if(a<=1.e-12)return false;upper*=g/a;}
 return upper<goal*(1-5e-13);
}
void rec(Tree t,int level){
 if(++calls>500000||level>295){fprintf(stderr,"limit %d %d\n",calls,level);exit(2);}
 depth=max(depth,level);static LP lp;new (&lp) LP();
 for(int i=0;i<8;i++)for(int j=8+i;j<24;j+=8){
  double*u=lp.add(1);u[j]=1;u[i]=1;
  u=lp.add();u[j]=-1;u[i]=1;
 }
 for(auto [i,j,s,l,h]:t.e){
   double x=double(l)/B,y=double(h)/B;
   double v=(norm(y)-norm(x))/(y-x),a=norm(x)-x*v,b=a+v;
   auto put=[&](double X,double Y,double r){
     double*u=lp.add();u[i]=u[j]=r;u[8+i]=X;u[8+j]=-X;u[16+i]=s*Y;u[16+j]=-s*Y;
   };
   put(a,b,1);put(-x,1-x,0);put(y,x*0+y-1,0);
 }
 double rad[25]={0.14884669764291553,0.14884669764291553,0.20710678118654757,0.20710678118654757,0.20710678118654757,0.20710678118654757,0.14884669764291553,0.14884669764291553},w[84]={};int best=-1;double error=-1;
 for(int step=0;step<53;step++){
   lp.cut(rad);
   if(!lp.solve()){fprintf(stderr,"LP at %d\n",calls);exit(3);}
   fill_n(rad,25,0.);fill_n(w,84,0.);
   for(int i=0;i<lp.count;i++)if(lp.row[i]<25)rad[lp.row[i]]=lp.a[i][25];
   for(int i=0;i<N;i++)if(lp.col[i]>=N+32&&lp.col[i]<N+116)w[lp.col[i]-N-32]=max(0.,lp.a[M-1][i]);
   double mx=*max_element(w,w+84);
   for (double& u:w)u=round((u/max(1.,mx/1000.))*1.e14)*1.e-14;
   bool ok=certify(w,t);
   if(!ok){
     for(int i=0;i<84;i+=3)w[i]+=0.000001;
     ok=certify(w,t);
     if(!ok)for(int i=0;i<84;i+=3)w[i]-=0.000001;
   }
   if(ok){
     leaves++;fprintf(out,"L");
     for(int j=0;j<84;j++)if(w[j]>0)fprintf(out," %d %lld",j,llround(w[j]*1.e14));
     fprintf(out,"\n");return;
   }
   double value=1;for(int i=0;i<8;i++)value*=max(0.,rad[i]);
   if((step>=4&&value>goal)||value>=pow(rad[24],8)*(1-1.e-13))break;
   for(int i=0;i<8;i++)rad[i]=max(rad[i],0.04);
 }
 for(int k=0;k<28;k++){
   auto [i,j,s,l,h]=t.e[k];if(h-l<2) continue;
   double x=rad[8+j]-rad[8+i],y=s*(rad[16+j]-rad[16+i]);
   double gap=rad[i]+rad[j]-hypot(x,y);
   double score=(max(0.,gap)+1.e-10*pow(double(h-l)/B,2))*(w[3*k]+0.025);
   if(score>error){best=k;error=score;}
 }
 if(best<0){fprintf(stderr,"no sector\n");exit(4);}
 if(level==295){for(auto x:rad)fprintf(stderr," %.13g",x);fprintf(stderr,"\n");for(auto e:t.e)fprintf(stderr,"%d%d %d %d\n",e.i,e.j,e.l,e.h);}
 auto &e=t.e[best];int h=e.h,m=e.l==0&&e.h==B?B/2-B/32:(e.l+e.h)/2;
 fprintf(out,"S %d\n",best);
 e.h=m;rec(t,level+1);e.h=h;e.l=m;rec(t,level+1);
}
int main(int argc,char**argv){
 if(argc>1)goal=atof(argv[1]);
 out=fopen("stable.txt","w");
 A p={0,1,2,3,4,5,6,7};
 do{
  bool skip=false;
  for(int z=0;z<8;z++){
   A q;for(int i=0;i<8;i++){
    int x=z&1?7-i:i,y=z&2?7-p[i]:p[i];
    if(z&4)swap(x,y);q[x]=y;
   }if(q<p)skip=true;
  }if(skip)continue;
  Tree t;int k=0;
  for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)t.e[k++]={i,j,p[i]<p[j]?1:-1};
  for(int i:p)fprintf(out,"%d",i);fprintf(out,"\n");
  rec(t,0);fprintf(stderr,"root ");for(int i:p)fprintf(stderr,"%d",i);
  fprintf(stderr," %d nodes %d leaves depth %d\n",calls,leaves,depth);
 }while(next_permutation(p.begin(),p.end()));
 fclose(out);
}
