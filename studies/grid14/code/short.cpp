#include "base.h"
#include "dual.h"
#include "ref.h"
I stages[6]={};
I leaves=0,counts[20]={},reps=0,done=0,failed=0;
void dfs(Perm p,int n,Perm u,Perm d){
 if(n==14){
   leaves++;
   int sz=representative(p);if(!sz)return;
   reps+=sz;
   int G=0;
   int k=weighted(p,G);
   if(k)stages[0]++;
   else{
     Fit f(p);
     if(f.proof(G))k=1,stages[1]++;
     else if(improve(p,183873397,G))k=2,stages[2]++;
     else if(bits[G]==5&&f.proof(G))k=3,stages[3]++;
     else if(refine(p,183873397))k=4,stages[4]++;
   }
   if(k)done++;
   else{
      if(failed<2000000){for(int i:p)cout<<"0123456789abcd"[i];cout<<"\n";}
      failed++;
   }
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
 for(int i=14;i>0;i--){sum+=fac*counts[i];fac*=i;}
 check(sum==87178291200ULL && sum==fac && leaves==reps);
 cerr<<"Avoiding five: "<<leaves<<" "<<done<<" "<<failed<<"\n";
 for(I t:stages)cerr<<t<<" ";cerr<<"\n";
 return failed?1:0;
}