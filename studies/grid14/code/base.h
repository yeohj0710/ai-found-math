// C++17, self-contained integer verifier. Run with no arguments.
// Every representative gets a certificate. An unresolved permutation is an error.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using namespace std;
using I=uint64_t;
using Perm=array<int,14>;
constexpr int full=16383;
constexpr int score[]={24000,6931,4055,2877,2231,1823,1542,1335,1178,1054,953,870,800,741,690,645,606,572,541,513,488,465,445,426,408,392,377,364,351,339,328,317,308,299,290,282,274,267,260,253,247,241,235,230,225,220,215,211,206,202,198,194,190,187,183,180,177,174,171,168};
constexpr I threshold[29]={0,1ULL,1ULL,1ULL,5ULL,101ULL,1297ULL,11223ULL,72776ULL,378549ULL,1654728ULL,6283824ULL,21245348ULL,65152837ULL,183873397ULL,483063279ULL,1192356588ULL,2786193646ULL,6202138633ULL,13221380725ULL,27111049964ULL,53678024518ULL,102954167121ULL,191829812511ULL,348083776420ULL,616433907541ULL,1067464079192ULL,1810585743005ULL,3012581722464ULL};
int least[16384],bits[16384];
void check(bool b){if(!b)throw runtime_error("invalid certificate");}
void init(){
 for(int i=1;i<=full;i++){
    least[i]=(i&1)?0:1+least[i/2];bits[i]=1+bits[i&(i-1)];
 }
}
// All eight symmetries of the permutation plot. Return the orbit size at its minimum.
int representative(const Perm& p){
 if(p[0]>6 || p[0]>p[13] || p[0]>13-p[13])return 0;
 Perm inv;for(int i=0;i<14;i++)inv[p[i]]=i;
 int equal=0;
 for(int flip=0;flip<8;flip++){
   const auto &a=(flip&4)?inv:p;
   for(int i=0;i<14;i++){
     int z=a[(flip&1)?13-i:i];
     if(flip&2)z=13-z;
     if(z<p[i])return 0;
     if(z>p[i])break;
     if(i==13)equal++;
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
int weighted(const Perm& p,int& G){
 int count[14]={},inc[14],dec[14];
 for(int k=1;k<=28;k++){
   int best=0;
   for(int i=0;i<14;i++){
     int a=0,b=0;
     for(int j=0;j<i;j++){
       if(p[j]<p[i])a=max(a,inc[j]);else b=max(b,dec[j]);
     }
     int extra=16384*score[count[i]]+(1<<i);
     inc[i]=a+extra;dec[i]=b+extra;
     best=max(best,max(inc[i],dec[i]));
   }
   int mask=best&full;
   check(mask && bits[mask]<=5 && monotone(p,mask));
   for(int x=mask;x;x&=x-1)count[least[x]]++;
   I product=1;
   for(int v:count)product*=v;
   if(product>=threshold[k])return k;
 }
 G=0;
 for(int k=0;k<5;k++){
    int ix=-1;
    for(int i=0;i<14;i++)if(!(G&(1<<i))&&(ix<0||count[i]<count[ix]))ix=i;
    G|=1<<ix;
 }
 return 0;
}
