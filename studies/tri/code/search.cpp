// Search for unequal equilateral triangles in a square. No third party libraries.
// c++ -std=c++17 -O3 search.cpp -o search ; ./search 12 123 500 12.tsv
#include <cmath>
#include <algorithm>
#include <random>
#include <cstdio>
#include <cstdlib>
#include <array>
#include <vector>
#include <fstream>
#include <iomanip>
using namespace std;
constexpr int N=55,M=4*N,H=10;
using V=array<double,M>;
const double rt=sqrt(3.), pi=acos(-1.), ac=1.7;
struct Pt{double x,y;};
int n,m;double W;mt19937_64 gen;
inline double dot(const V&a,const V&b){double t=0;for(int i=0;i<m;i++)t+=a[i]*b[i];return t;}
double eval(const V& z,V&g,double mu,double* safe=nullptr){
  fill_n(g.data(),m,0.); double f=0,scale=1.;Pt d[N][3];
  for(int a=0;a<n;a++){
   int i=a*4;double x=z[i],y=z[i+1],r=z[i+2],angle=z[i+3]*ac;
   if(r<0.02)return 1.e100;
   f-=log(r);g[i+2]=-1/r;
   double c=cos(angle),s=sin(angle);
   d[a][0]={c,s}; d[a][1]={-.5*(c+rt*s),.5*(rt*c-s)};d[a][2]={-.5*(c-rt*s),-.5*(rt*c+s)};
   for(auto t:d[a]){
    double xx=x+r*t.x,yy=y+r*t.y,dx=xx<0?xx:xx>W?xx-W:0,dy=yy<0?yy:yy>W?yy-W:0;
    if(dx||dy){
     f+=.5*mu*(dx*dx+dy*dy);
     g[i]+=mu*dx;g[i+1]+=mu*dy;g[i+2]+=mu*(dx*t.x+dy*t.y);g[i+3]+=mu*ac*r*(dy*t.x-dx*t.y);
     if(safe&&dx)scale=min(scale,1-dx/(r*t.x));
     if(safe&&dy)scale=min(scale,1-dy/(r*t.y));
    }
   }
  }
  for(int a=0;a<n;a++)for(int b=0;b<a;b++){
   int i=4*a,j=4*b;double x=z[j]-z[i],y=z[j+1]-z[i+1],ri=z[i+2],rj=z[j+2];
   if(x*x+y*y>(ri+rj)*(ri+rj))continue;
   int u=0,v=0,t=0;
   double lo=x*d[a][0].x+y*d[a][0].y,hi=x*d[b][0].x+y*d[b][0].y,C=d[a][0].x*d[b][0].x+d[a][0].y*d[b][0].y;
   for(int k=1;k<3;k++){
    double l=x*d[a][k].x+y*d[a][k].y,h=x*d[b][k].x+y*d[b][k].y,c=d[a][0].x*d[b][k].x+d[a][0].y*d[b][k].y;
    if(l<lo)lo=l,u=k;if(h>hi)hi=h,v=k;if(c>C)C=c,t=k;
   }
   double A=.5*ri+C*rj,B=.5*rj+C*ri,da=A+lo,db=B-hi;
   if(da<=0||db<=0)continue;
   double S=d[a][0].x*d[b][t].y-d[a][0].y*d[b][t].x;
   bool left=da<db;double pen=left?da:db,w=mu*pen;
   if(safe)scale=min(scale,max(-lo/A,hi/B));
   f+=.5*w*pen;Pt vec=left?d[a][u]:d[b][v];double xg=(left?w:-w)*vec.x,yg=(left?w:-w)*vec.y;
   g[j]+=xg;g[j+1]+=yg;g[i]-=xg;g[i+1]-=yg;g[i+2]+=w*(left?.5:C);g[j+2]+=w*(left?C:.5);
   double p=ac*w*S*(left?rj:ri);
   g[i+3]+=p;g[j+3]-=p;g[(left?i:j)+3]+=ac*(y*xg-x*yg);
  }
  if(safe)*safe=scale;
  return f;
}
void minimize(V&z,double mu,int steps){
 V g,h,q,w;V S[H],Y[H];double rho[H],al[H],gamma=.12/mu;
 int k=0;double f=eval(z,g,mu);
 for(int it=0;it<steps;it++){
   copy_n(g.data(),m,q.data());
   for(int a=k-1;a>=max(0,k-H);a--){int j=a%H;al[j]=rho[j]*dot(q,S[j]);for(int l=0;l<m;l++)q[l]-=al[j]*Y[j][l];}
   for(int l=0;l<m;l++)q[l]*=gamma;
   for(int a=max(0,k-H);a<k;a++){int j=a%H;double zt=al[j]-rho[j]*dot(q,Y[j]);for(int l=0;l<m;l++)q[l]+=zt*S[j][l];}
   double gd=dot(g,q);if(gd<1.e-19)break;
   double step=1,fn;
   for(;;){for(int l=0;l<m;l++)w[l]=z[l]-step*q[l];fn=eval(w,h,mu);
    if(fn<=f-.0001*step*gd)break;step*=.5;if(step<1e-11)return;}
   int j=k%H;
   for(int l=0;l<m;l++){S[j][l]=w[l]-z[l];Y[j][l]=h[l]-g[l];z[l]=w[l];g[l]=h[l];}
   double sy=dot(S[j],Y[j]);
   if(sy>1.e-20){rho[j]=1/sy;gamma=sy/dot(Y[j],Y[j]);++k;}else{k=0;gamma=.12/mu;}
   if(f-fn<1e-13&&it>12)break;f=fn;
 }
}
double score(V& z){
 V g;double s;eval(z,g,1,&s);double f=1;
 for(int i=0;i<m;i+=4){z[i+2]*=s; f*=z[i+2]*rt/W;}return f;
}
double randu(){return generate_canonical<double,52>(gen);}
int main(int argc,char**argv){
 if(argc<5)return 1;n=atoi(argv[1]);if(n<2||n>N)return 1;
 m=4*n;W=sqrt(n*.6);gen.seed(atoi(argv[2]));int rounds=atoi(argv[3]);
 vector<pair<double,V>> elite;double best=0;
 for(int turn=0;turn<rounds;turn++){
 V z={};
 if(!turn&&argc>5){ifstream src(argv[5]);for(int i=0;i<m;i+=4){if(!(src>>z[i]>>z[i+1]>>z[i+2]>>z[i+3]))return 2;z[i]*=W;z[i+1]*=W;z[i+2]*=W;z[i+3]/=ac;}}
 else if(turn<8||randu()<.34){
  double angle=pi/6*(gen()%2);
  for(int i=0;i<m;i+=4){
   z[i]=.25+randu()*(W-.5);z[i+1]=.25+randu()*(W-.5);z[i+2]=.45;
   z[i+3]=(turn%3==0?angle+pi/3*(gen()%2)+.1*randu():2*pi/3*randu())/ac;
  }
 }else{
  z=elite[int((elite.size()-.001)*pow(randu(),2))].second;
  int cnt=1+int(randu()*n*.32);for(int k=0;k<cnt;k++){
   int i=(gen()%n)*4;z[i+3]+=randu()*2*pi/3/ac;
   if(randu()<.28){z[i]=.25+randu()*(W-.5);z[i+1]=.25+randu()*(W-.5);}
   else{z[i]+=(randu()-.5)*.45;z[i+1]+=(randu()-.5)*.45;}
  }
 }
 minimize(z,25,90);minimize(z,500,130);minimize(z,15000,110);
 V temp=z;double approx=score(temp);
 if(elite.size()>14&&approx<.97*elite.back().first)continue;
 for(double mu:{3e5,1e7,5e8})minimize(z,mu,120);
 double val=score(z);if(!(val>0))continue;
 if(best<val){
  best=val;ofstream out(argv[4]);out<<setprecision(17);
  for(int i=0;i<m;i+=4)out<<z[i]/W<<" "<<z[i+1]/W<<" "<<z[i+2]/W<<" "<<z[i+3]*ac<<"\n";
  printf("%d %d %.14g\n",n,turn,val);fflush(stdout);
 }
 bool exists=false;for(auto &p:elite)if(abs(p.first/val-1)<1.e-6){if(val>p.first)p={val,z};exists=true;break;}
 if(!exists){elite.push_back({val,z});sort(elite.rbegin(),elite.rend());if(elite.size()>16)elite.pop_back();}
 }
}
