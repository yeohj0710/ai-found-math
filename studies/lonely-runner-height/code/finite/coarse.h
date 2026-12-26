// Counting obstructions in a band of roots. Part of the finite proof.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <vector>
namespace bands {
using namespace std;
static constexpr int MAXC=5201;
struct Rate{
 int phi,e;
 bool operator<(const Rate&b)const{return phi*b.e<b.phi*e;}
};
static vector<Rate> cost[MAXC+1];
static const vector<int> J={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,28,29,30,34,36,38,40,42,44,46,48};
struct Band{int a,b,maxmult;};
vector<Band> easy;
void init(){
 vector<Rate> reps;
 for(int c=1;c<=MAXC;c+=2){
   if(c>1){
     int e=c-1,v=0,x=e;
     while(x%2==0){++v;x/=2;}
     if(v%2){
       int phi=0;for(int i=1;i<e;++i)phi+=gcd(i,e)==1;
       Rate key{phi,e}; reps.insert(lower_bound(reps.begin(),reps.end(),key),key);
     }
   }
   cost[c]=reps;
   for(int i=0;i<(int)reps.size();++i)assert(100LL*i*reps[i].e<=68LL*c*reps[i].phi);
 }
 for(auto r:vector<array<int,2>>{{10,13},{3,4},{2,3},{1,2},{4,5}}){
    int a=r[0],b=r[1],m=0;
    for(int j:J){int w=0;for(int k:J)if(k*b>j*a&&k<=j)++w;m=max(m,w);}
    easy.push_back({a,b,m});
 }
}
struct Table{
 int X=-1,D=-1;
 vector<int> sums;
 void prepare(int x,int d){
    if(x==X&&d==D)return;
    X=x;D=d;vector<uint8_t>cnt(48*x+1,0);
    for(int j:J)for(int y=d*j;y<=x*j;y+=j)++cnt[y];
    array<int,49> hist{};
    for(auto b:cnt)++hist[b];
    sums.clear();sums.push_back(0);
    int i=48;
    for(int k=1;k<=MAXC/2;++k){
       while(i>0&&!hist[i])--i;
       sums.push_back(sums.back()+i);
       if(i)--hist[i];
    }
 }
};
Table tables[12];
int test(int n,int last,const vector<int>&C){
 const int h=C.back(),c=C.front();
 assert(C.size()==4&&h<=MAXC&&h<=n/8&&last>=n);
 if(n<35000)return 0;
 int X=(n-h)/96;
 assert(2*(2*n+h-8*X)>3*last);
 int sum=accumulate(C.begin(),C.end(),0);
 for(auto r:easy){
    int D=max((h+1)/2,r.a*X/r.b+1);
    int L=8*(X-D)+1+c-4*h;
    if(100LL*L>3LL*r.maxmult*68*sum)return 1;
 }
 if(8*X+1+c<=4*h)return 0;
 for(int w:{6,5,7,4,8,3,9,2,1,0,10}){
    int D=max((h+1)/2,X*w/12+1);
    int L=8*(X-D)+1+c-4*h;
    if(L<=0)continue;
    auto& T=tables[w];
    T.prepare(X,D);
    bool passed=true;
    int oldnum=0,oldden=1;
    for(auto it=cost[h].rbegin();it!=cost[h].rend();++it){
      if(it->phi*oldden==oldnum*it->e)continue;
      oldnum=it->phi;oldden=it->e;
      int upper=0;
      for(int f:C){
        int k=int(upper_bound(cost[f].begin(),cost[f].end(),*it)-cost[f].begin())-1;
        if(k<0){upper=-1;break;}
        upper+=T.sums.at(k);
      }
      if(1LL*L*it->phi<=3LL*upper*it->e){passed=false;break;}
    }
    if(passed)return 2;
 }
 return 0;
}
}
