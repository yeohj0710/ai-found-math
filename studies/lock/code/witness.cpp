#define main test_all
#include "verify.cpp"
#undef main
#include <string>
bool witness(const Perm& p,int B,int E,int F){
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
       for(int m:masks)cout<<" "<<m;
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
bool solve(const Perm& p){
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
                if(monotone(p,C|pair)&&monotone(p,C|(E^pair))&&witness(p,B,E,F)){
    for(int m:{A,B,C,D,E,F,pair})cout<<" "<<m;
    return true;
 }
             }
          }
       }
    }
 }
 return false;
}


int main(){
 init();string word;Perm p;int k;
 while(cin>>word>>k){
    for(int i=0;i<13;i++)p[i]=word[i]>'9'?word[i]-'a'+10:word[i]-'0';
    check(k==representative(p)&&!weighted(p)&&!improve(p,32735000));
    cout<<word;check(solve(p));cout<<"\n";
 }
}
