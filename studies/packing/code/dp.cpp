#include <cstdio>
#include <cmath>
#include <algorithm>
using namespace std;
constexpr int N=32,M=100;
double a[M+1][M+1][N+1];
int main(){
for(int w=1;w<=M;w++)for(int h=1;h<=w;h++){
 double* t=a[w][h];t[1]=h;
 for(int k=0;k<2;k++){
 int W=k?h:w,H=k?w:h;
 for(int i=1;i<=W/2;i++){
 double *x=a[i][H],*y=a[W-i][H];
 for(int r=1;r<N;r++)for(int s=1;s+r<=N;s++)t[r+s]=max(t[r+s],x[r]*y[s]);}}
 copy(t,t+N+1,a[h][w]);
 if(w==h)for(int n=1;n<=30;n++)printf("%d %d %.17g\n",w,n,t[n]/pow((double)w,n));
}
}