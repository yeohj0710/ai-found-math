// C++17, self-contained integer verifier. Run with no arguments.
// Every representative gets a certificate. An unresolved permutation is an error.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using namespace std;
using I=uint64_t;
using Perm=array<int,12>;
constexpr int full=4095;
constexpr int score[]={30000,6931,4055,2877,2231,1823,1542,1335,1178,1054,953,870,800,741,690,645,606,572,541,513,488,465,445,426,408,392,377,364,351,339,328,317,308,299,290,282,274,267,260,253,247,241,235,230,225,220,215,211,206,202,198,194,190,187,183,180,177,174,171,168};
I threshold[61];
int least[4096],bits[4096];
void check(bool b){if(!b)throw runtime_error("invalid certificate");}
void init(){
 for(int i=1;i<=full;i++){
    least[i]=(i&1)?0:1+least[i/2];bits[i]=1+bits[i&(i-1)];
 }
 // ceil(6830674 * (k/12)^12) by long division. D=12^12.
 constexpr I D=8916100448256ULL;
 for(I k=1;k<=60;k++){
   I q=0,r=6830674;
   for(int j=0;j<12;j++){q=q*k+(r*k)/D;r=r*k%D;}
   threshold[k]=q+(r!=0);
 }
}
// All eight symmetries of the permutation plot. Return the orbit size at its minimum.
int representative(const Perm& p){
 if(p[0]>5 || p[0]>p[11] || p[0]>11-p[11])return 0;
 Perm inv;for(int i=0;i<12;i++)inv[p[i]]=i;
 int equal=0;
 for(int flip=0;flip<8;flip++){
   const auto &a=(flip&4)?inv:p;
   for(int i=0;i<12;i++){
     int z=a[(flip&1)?11-i:i];
     if(flip&2)z=11-z;
     if(z<p[i])return 0;
     if(z>p[i])break;
     if(i==11)equal++;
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
// One monotone chain of length n, or zero.
int seek(const Perm& p,int available,int n){
 int up[12],dn[12];
 for(int x=available;x;x&=x-1){
   int i=least[x],a=0,b=0;
   for(int y=available^x;y;y&=y-1){
     int j=least[y];
     if(p[j]<p[i]){if(bits[up[j]]>bits[a])a=up[j];}
     else if(bits[dn[j]]>bits[b])b=dn[j];
   }
   up[i]=a|(1<<i);dn[i]=b|(1<<i);
   if(bits[up[i]]>=n)return up[i];
   if(bits[dn[i]]>=n)return dn[i];
 }
 return 0;
}
// Each selected chain contributes one copy of its inequality.
// Scores are only a search heuristic. The proof uses the recomputed counts.
int weighted(const Perm& p){
 int count[12]={},inc[12],dec[12];
 for(int k=1;k<=60;k++){
   int best=0;
   for(int i=0;i<12;i++){
     int a=0,b=0;
     for(int j=0;j<i;j++){
       if(p[j]<p[i])a=max(a,inc[j]);else b=max(b,dec[j]);
     }
     int extra=4096*score[count[i]]+(1<<i);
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
 return 0;
}
// Six inequalities yield the exact algebraic upper bound.
bool sharp(const Perm& p){
 int four[495],n=0;
 for(int x=1;x<=full;x++)if(bits[x]==4&&monotone(p,x))four[n++]=x;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   if(four[i]&four[j])continue;
   int R=full^(four[i]|four[j]);
   for(int T=R;T;T=(T-1)&R){
     if(bits[T]!=2)continue;
     int first=T&-T,second=T^first;
     if(!monotone(p,R^first)||!monotone(p,R^second))continue;
     for(int h=0;h<n;h++)if((four[h]&R)==T)
        for(int l=h+1;l<n;l++)
          if((four[l]&R)==T&&(four[h]&four[l])==T)return true;
   }
 }
 return false;
}
int classify(const Perm& p){
 int m=seek(p,full,6);
 if(m){check(bits[m]==6&&monotone(p,m));return 0;}
 int f=seek(p,full,5);
 if(f){
   int g=seek(p,full^f,4);
   if(g){
     check(!(g&f)&&bits[f]==5&&bits[g]==4&&monotone(p,f)&&monotone(p,g));
     return 1;
   }
 }
 if(weighted(p)>0)return 2;
 if(sharp(p))return 3;
 return 4;
}
int main(){
 init();
 Perm p;for(int i=0;i<12;i++)p[i]=i;
 I reps[5]={},all[5]={},seen=0,covered=0;
 do {
    ++seen;
    int mult=representative(p);
    if(!mult)continue;
    int c=classify(p);
    if(c==4){cerr<<"Unresolved ";for(int v:p)cerr<<v<<" ";cerr<<"\n";return 1;}
    reps[c]++;all[c]+=mult;covered+=mult;
 } while(next_permutation(p.begin(),p.end()));
 check(seen==479001600 && covered==seen);
 for(int c=0;c<4;c++)cout<<c<<" "<<reps[c]<<" "<<all[c]<<"\n";
 cout<<"PASS "<<covered<<" permutations, 0 unresolved.\n";
 return 0;
}
