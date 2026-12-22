#include <cmath>
#include <vector>
struct Fit{
 const Perm& p;
 int gt[14]={},lt[14]={};
 int path[2000],n=0;
 Fit(const Perm& q):p(q){
   for(int i=13;i>=0;--i)for(int j=i+1;j<14;j++)
      (p[j]>p[i]?gt[i]:lt[i])|=1<<j;
 }
 void grow(int mask,int avail,int* dir,int w,int G){
    if(w==9){path[n++]=mask;return;}
    if(w>=8)return;
    for(int j=avail;j;j&=j-1){
       int x=j&-j;grow(mask|x,dir[least[x]],dir,w+2+bool(G&x),G);
    }
 }
 bool proof(int G){
    n=0;
    for(int* d:{gt,lt})grow(0,full,d,0,G);
    if(n<8||n>130)return false;
    constexpr int W=160;
    double T[15][W]={};int basis[14];
    for(int i=0;i<14;i++){
       T[i][n+14]=(G&(1<<i))?6:9;
       T[i][n+i]=1;basis[i]=n+i;
    }
    for(int k=0;k<n;k++){
       int u=path[k];T[14][k]=bits[u];
       for(int j=u;j;j&=j-1)T[least[j]][k]=1;
    }
    for(int it=0;it<85;it++){
       int j=-1;
       for(int i=0;i<n+14;i++)if(T[14][i]>1e-7&&(j<0||T[14][i]>T[14][j]))j=i;
       if(j==-1)break;
       int row=-1;
       for(int i=0;i<14;i++)if(T[i][j]>1e-7&&(row<0||T[i][n+14]*T[row][j]<T[row][n+14]*T[i][j]))row=i;
       if(row<0)return false;
       basis[row]=j;
       double a=1/T[row][j];
       for(int l=0;l<n+15;l++)T[row][l]*=a;
       for(int i=0;i<15;i++)if(i!=row){
          double v=T[i][j];if(v==0)continue;
          for(int l=0;l<n+15;l++)T[i][l]-=T[row][l]*v;
       }
    }
    int den=1;
    for(int i=0;i<14;i++)if(basis[i]<n){
       double v=T[i][n+14];if(!(v>=-0.0001&&v<10))return false;
       int j=den;
       while(j<=16384 && abs(v*j-round(v*j))>1e-6)j+=den;
       if(j>16384)return false;
       den=j;
    }
    for(int scale:{den}){
       int count[14]={},total=0;
       for(int i=0;i<14;i++){
          if(basis[i]>=n)continue;
          double r=T[i][n+14];
          if(!(r>=-0.0001&&r<=10))return false;
          int v=int(r*scale+.5);
          int m=path[basis[i]];
          check(monotone(p,m));
          total+=v;
          for(int x=m;x;x&=x-1)count[least[x]]+=v;
       }
       if(total!=28*scale)continue;
       int k=0;
       for(int x:count){if(x==6*scale)k++;else if(x!=9*scale){k=-100;break;}}
       if(k==5)return true;
    }
    return false;
 }
};
