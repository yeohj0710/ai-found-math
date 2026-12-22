// Secondary certificate for MKT01. The input comes from trips.py.
// A branch surviving to depth 32 is a verification failure.
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=10,M=7,H=173;
struct Block { int u,v,release,p; };
struct Path { int cost; vector<Block> a; };
struct Stop { int t,m; };
struct Visit { int k,t,e; const Block* b; int d; };
vector<Path> choices[N];
vector<Visit> trace,ms[M];
int T[M][M],pi[M],B,score[N],offset[M][64];
const Path* path[N];int pos[N],due[N];
long long cnt[64],nodes=0;
bool tight;
bool prepare(){
 for(int u=0;u<M;u++){
  for(int v=0;v<M;v++)cin>>T[u][v];
  pi[u]=T[u][0];
 }
 cin>>B;
 if(B!=-10)return false;
 for(int j=0;j<N;j++){
  int size;cin>>size;if(!cin||size<1)return false;
  score[j]=1000;
  for(int i=0;i<size;i++){
   Path x; int l;cin>>x.cost>>l;
   if(!cin||l<1||l>6||x.cost<0)return false;
   x.a.resize(l);
   for(auto &b:x.a){
    cin>>b.u>>b.v>>b.release>>b.p;
    if(!cin||b.u<0||b.u>=M||b.v<=0||b.v>=M)return false;
   }
   auto b=x.a.back();score[j]=min(score[j],x.cost+b.p-pi[b.v]);
   choices[j].push_back(x);
  }
  sort(choices[j].begin(),choices[j].end(),[](auto &a,auto &b){return a.cost<b.cost;});
 }
 for(int u=0;u<M;u++)for(int r=0;r<64;r++){
  for(int v=1;v<M;v++)if(T[v][u]+pi[u]-pi[v]<=r)
   offset[u][r]=max(offset[u][r],r+pi[v]-pi[u]);
 }
 return bool(cin);
}
// If one vehicle ends at 1 and no other job can end there,
// each earlier drop there has to be followed by a pickup there.
bool balanced(int a,int b,int i,int j,int r){
 if((i==1)+(j==1)!=1)return false;
 for(int u=0;u<M;u++)if(u!=1 && T[u][1]+pi[1]-pi[u]<=r)return false;
 for(int h=0;h<N;h++)if(h!=a&&h!=b)
  for(auto &x:choices[h])if(x.cost<=r && x.a.back().v==1)return false;
 return true;
}
bool fits(const Block& b,int e,int d){
 // All runs inside a common interval fit in its length.
 auto& row=ms[b.v];
 int sum=b.p;
 for(auto &w:row)if(w.e>=e&&w.d<=d)sum+=w.b->p;
 if(sum>d-e)return false;
 for(auto &w:row)if(w.d>d){
  int total=b.p;
  for(auto &y:row)if(y.e>=e&&y.d<=w.d)total+=y.b->p;
  if(total>w.d-e)return false;
 }
 return true;
}
void push(int k,const Block &b,int e,int d){
 Visit w{k,e-T[b.u][b.v],e,&b,d};
 trace.push_back(w);ms[b.v].push_back(w);
}
void pop(){ms[trace.back().b->v].pop_back();trace.pop_back();}
bool dfs(Stop F[2],int cut,int r){
 ++nodes;++cnt[trace.size()];
 if(trace.size()>=32)return true;
 for(int k=0;k<2;k++)if(F[k].t>cut+offset[F[k].m][r])return false;
 if(tight&&r==0){
  // The earliest drop here would have to wait for positive processing.
  for(int h=0;h<N;h++)if(path[h])
   for(int i=0;i<pos[h];i++)if(path[h]->a[i].v==1)return false;
 }
 for(int k=0;k<2;k++){
  auto old=F[k],other=F[1-k];
  if(old.t<=0)continue;
  int u=old.m;
  for(int j=0;j<N;j++){
   auto p=path[j];int h=pos[j],d=due[j];
   if(p&&h==0)continue;
   for(int idx=0;idx<(p?1:(int)choices[j].size());idx++){
    auto q=p?p:&choices[j][idx];int c=p?0:q->cost;if(c>r)break;
    int count=p?h:(int)q->a.size(), deadline=p?d:H;
    auto& b=q->a[count-1];int v=b.v;
    if(tight&&v==1&&u!=1)continue;
    int avail=r-c-(T[v][u]+pi[u]-pi[v]);
    if(avail<0)continue;
    int latest=old.t-T[v][u];
    int emax=min({cut,deadline-b.p,latest}),emin=max(latest-avail,b.release);
    for(int e=emax;e>=emin;e--){
     int rem=avail-latest+e;
     if(other.t>e+offset[other.m][rem])break;
     if(!fits(b,e,deadline))continue;
     F[k]={e-T[b.u][v],b.u};
     path[j]=q;pos[j]=count-1;due[j]=F[k].t;
     push(k,b,e,deadline);
     if(dfs(F,e,rem))return true;
     pop();F[k]=old;path[j]=p;pos[j]=h;due[j]=d;
    }
   }
  }
 }
 return false;
}
bool top(int a,int b){
 for(auto &x:choices[a]){
  auto &i=x.a.back();
  int g=x.cost+i.p-pi[i.v];if(g+score[b]>B)continue;
  for(auto &y:choices[b]){
   auto &j=y.a.back();
   int r=B-g-(y.cost+j.p-pi[j.v]);if(r<0)continue;
   if(r>=64)return true;
   tight=balanced(a,b,i.v,j.v,r);
   for(int da=0;da<=r;da++)for(int db=0;db<=r-da;db++){
    int e=H-i.p-da,f=H-j.p-db;
    if(e<i.release||f<j.release)continue;
    if(i.v==j.v&&min(e,f)+i.p+j.p>H)continue;
    Stop F[2]={{e-T[i.u][i.v],i.u},{f-T[j.u][j.v],j.u}};
    path[a]=&x;pos[a]=(int)x.a.size()-1;due[a]=F[0].t;
    path[b]=&y;pos[b]=(int)y.a.size()-1;due[b]=F[1].t;
    push(0,i,e,H);push(1,j,f,H);
    if(dfs(F,H,r-da-db))return true;
    pop();pop();path[a]=path[b]=nullptr;
   }
  }
 }
 return false;
}
int main(){
 if(!prepare())return 2;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){
  if(score[a]+score[b]>B)continue;
  long long start=nodes;
  if(top(a,b)){cerr<<"Unexcluded branch\n";return 1;}
  cout<<a+1<<" "<<b+1<<" "<<nodes-start<<"\n";
 }
 cout<<"Visits "<<nodes<<"\n";
 for(int i=0;i<64;i++)if(cnt[i])cout<<i<<" "<<cnt[i]<<"\n";
 cout<<"EXCLUDED all distinct final pairs in case 5\n";
}
