#pragma once
// Several choices of implications for each candidate speed.
#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
#include <tuple>
#include "early.h"
namespace extra{
using namespace std;
struct Imp{int K,s,zeros,m,guard;vector<int> J;};
vector<Imp> table;
void readrows(){
    ifstream in("rays.txt"); string row;
    while(getline(in,row)){
        istringstream a(row);Imp r;
        a>>r.K>>r.s>>r.zeros>>r.m>>r.guard; assert(a);
        int j;while(a>>j)r.J.push_back(j);
        assert(!r.J.empty());table.push_back(r);
    }
    assert(table.size()==63 && table[0].J==bands::J);
}
struct Rule{int id,base,x,fee;};
struct Help{int u,fee;};
struct Instance{
    int n,b,t,h,Nc;
    int stamp=0;
    vector<int>C;
    vector<int> cap,mark,cnt;
    vector<vector<Rule>> at;
    vector<int> R;
    
    Instance(int left,int right,int denom,const vector<int>&offsets):n(left),b(right),t(right/denom),C(offsets){
        h=C.back();Nc=int(C.size());
        mark.assign(n*Nc,0);cnt.assign(n*Nc,0);
        at.resize((n+3)/4+2);
        for(int i=0;i<Nc;++i){
            int c=C[i],p=2*n+c;
            // When t is 5 or 6, transfer the small-offset bound at c-2.
            int k=c/2;
            if(t<=4)k=early::cap(c,t);
            if(5<=t && t<=6 && 33<=c && c<=171){
                k=early::cap(c-2,4)+1;
                if(c-2*(b-n)==31)k=max(k,10);
            }
            cap.push_back(k);
            assert(c>=31 && c-2*(b-n)>=31&&8*c<=n && p>2*b+t);
            for(int l=0;l<(int)table.size();++l){
                auto&r=table[l];
                int hi=(n-c)/r.K;
                if(r.zeros&&r.s>1)hi=min(hi,(p-2*b-t-1)/(r.s-1));
                for(int x=(c+r.s-1)/r.s;x<=hi;++x){
                    int z=r.m*x-c;
                    if(z<=0||2*(2*n-z)<=3*b)continue;
                    assert(z%2==1 && c<=r.s*x && r.K*x<=n-c);
                    if(r.guard){
                        if((r.guard&2)&&(p-x)%3==0)continue;
                        if((r.guard&4)&&(p-2*x)%3==0)continue;
                    }
                    int v=z/2;
                    assert(0<=v && v<int(at.size()));
                    if(at[v].empty())R.push_back(v);
                    at[v].push_back({l,i,x,0});
                    for(int j:r.J)++cnt[i*n+x*j];
                }
            }
        }
        for(int v:R){
            for(Rule& z:at[v])for(int j:table[z.id].J)z.fee+=cnt[z.base*n+z.x*j]-1;
            sort(at[v].begin(),at[v].end(),[](auto&a,auto&b){return tie(a.fee,a.base,a.id,a.x)<tie(b.fee,b.base,b.id,b.x);});
        }
        sort(R.begin(),R.end(),greater<int>());
    }
    vector<int> budget(const vector<int>&P){
        vector<int> k=cap;
        vector<bool> used(h+1,false);
        int total=-1,i=0;
        for(int a:P){
            while(i<Nc&&C[i]<=a){k[i]=min(k[i],total);++i;}
            if(!used[a/2]){++total;used[a]=true;}
        }
        for(;i<Nc;++i)k[i]=min(k[i],total);
        return k;
    }
    bool reject(int e, int S, const vector<int>&K){
        ++stamp;int need=1;
        for(int i=0;i<Nc;++i)if(S>>i&1)need+=K[i];
        int d=e/2; vector<Help> tests;
        auto tryone=[&](int v)->bool{
            array<Rule,3> found{};
            int j=0;
            for(int u:{v-d,v,v+d}){
                bool assigned=false;
                for(auto&a:at[u]){
                    if(!(S>>a.base&1))continue;
                    bool ok=true;
                    if(K[a.base])for(int y:table[a.id].J)if(mark[a.base*n+a.x*y]==stamp){ok=false;break;}
                    if(ok){found[j++]=a;assigned=true;break;}
                }
                if(!assigned)return false;
            }
            for(auto&a:found)if(K[a.base])for(int y:table[a.id].J)mark[a.base*n+a.x*y]=stamp;
            return true;
        };
        for(int v:R){
            if(v<d || v+d>=int(at.size()) || at[v-d].empty()||at[v+d].empty())continue;
            if(!early::coprime(2*n-1-2*v,e))continue;
            int fee=0;
            for(int u:{v-d,v,v+d}){
                bool yes=false;
                for(auto&a:at[u])if(S>>a.base&1){if(K[a.base])fee+=a.fee;yes=true;break;}
                if(!yes){fee=-1;break;}
            }
            if(fee>=0)tests.push_back({v,fee});
        }
        if(int(tests.size())<need)return false;
        sort(tests.begin(),tests.end(),[](auto&a,auto&b){return a.fee<b.fee||(a.fee==b.fee&&a.u>b.u);});
        for(auto test:tests)if(tryone(test.u)&&--need==0)return true;
        return false;
    }
    bool covers(){
        vector<int>P;
        for(int e=2;e<h;e+=2)P.push_back(e);
        int all=(1<<Nc)-1;
        vector<int> masks{all};
        for(int j=1;j<all;++j)masks.push_back(j);
        for(int limit:{C[0],C[2],C.back()}){
            int prev;
            do {
                prev=int(P.size());
                auto K=budget(P);
                if(K.front()<0)return true;
                vector<int> left;
                for(int e:P){
                    bool cut=false;
                    if(e<limit)for(int S:masks)if(reject(e,S,K)){cut=true;break;}
                    if(!cut)left.push_back(e);
                }
                P.swap(left);
                if(P.empty()||P[0]>=C[0])return true;
            }while(int(P.size())<prev);
        }
        return false;
    }
};
}
