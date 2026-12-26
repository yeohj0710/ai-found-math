// Pairwise disjoint charges, specialized to the first implication.
#pragma once
#include "coarse.h"
namespace early{
using namespace std;
using U64=uint64_t;
constexpr int xmax=3071,words=(xmax+64)/64;
using Bits=array<U64,words>;
static Bits clashes[xmax+1];
static vector<uint8_t> units[bands::MAXC+1];
inline bool coprime(int u,int e){
    auto &row=units[e];
    if(row.empty()){
        row.resize(e);
        for(int a=0;a<e;++a)row[a]=(gcd(a,e)==1);
    }
    return row[u%e]!=0;
}
inline void init(){
    for(int x=1;x<=xmax;++x)for(int j:bands::J)for(int k:bands::J){
        if((j*x)%k)continue;
        int v=j*x/k;
        if(v<=xmax)clashes[x][v/64]|=U64(1)<<(v%64);
    }
}
inline int cap(int c,int t){
    if(t<=4 && c<=169)return c/(c<=67?6:c<=113?5:4);
    return c/2;
}
inline vector<int> upper(const vector<int>& C,const vector<int>&P,int t){
    vector<uint8_t> used(C.back()+1);
    vector<int> k;
    int total=-1;size_t i=0;
    for(int e:P){
        while(i<C.size()&&C[i]<=e){k.push_back(min(cap(C[i],t),total));++i;}
        if(!used[e/2]){used[e]=1;++total;}
    }
    while(i<C.size()){k.push_back(min(cap(C[i],t),total));++i;}
    return k;
}
bool reject(int e,int n,const vector<int>&C,const vector<int>&K){
    for(int r:{1,3,5,7}){
        int delta[3],idx[3];
        int lo=0,hi=(n-C.front())/96,S=0,need=1;
        for(int j=0;j<3;++j){
            int v=r+(j-1)*e;
            int k=0;
            while(k<4&&(v+C[k])%8)++k;
            assert(k<4);
            int c=C[k],d=(v+c)/8;
            delta[j]=d;idx[j]=k;
            S|=1<<k;
            lo=max(lo,(c+1)/2-d);
            hi=min(hi,(n-c)/96-d);
        }
        for(int i=0;i<4;++i)if(S>>i&1)need+=K[i];
        if(hi-lo<need-1)continue;
        Bits used[4]={};
        for(int z=hi;z-lo+1>=need;--z){
            bool ok=true;
            for(int j=0;j<3;++j){
                int x=z+delta[j];
                if(used[idx[j]][x/64]>>(x%64)&1){ok=false;break;}
            }
            if(!ok||!coprime(2*n-r-8*z,e))continue;
            if(--need==0)return true;
            for(int j=0;j<3;++j)if(K[idx[j]]){
                int x=z+delta[j];
                auto &a=used[idx[j]];
                auto &b=clashes[x];
                for(int w=0;w<=n/(96*64);++w)a[w]|=b[w];
            }
        }
    }
    return false;
}
bool covers(int n,int b,int t,const vector<int>&C){
    if(n/96>xmax)return false;
    assert(int(C.size())==4&&n<=b&&C.front()-2*(b-n)>=31&&C.back()*8<=n);
    assert(2*(2*n-7-8*(n/96))>3*b);
    vector<int>P;
    for(int e=2;e<C.back();e+=2)P.push_back(e);
    for(int hi:{C[0],C[2],C[3]}){
        bool changed=true;
        while(changed){
            auto K=upper(C,P,t);
            if(*min_element(K.begin(),K.end())<0)return true;
            auto it=remove_if(P.begin(),P.end(),[&](int e){return e<hi&&reject(e,n,C,K);});
            changed=(it!=P.end());
            P.erase(it,P.end());
            if(P.empty()||P.front()>=C.front())return true;
        }
    }
    return false;
}
}
