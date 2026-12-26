// Build with C++17, assertions enabled. Run from the directory with rays.txt.
#ifdef NDEBUG
#error Assertions are required.
#endif
#include "extra.h"
#include <string>
#include <iostream>
using namespace std;
constexpr int lower_n=5000,upper_n=20000000,denominator=5000;
void print_open(int n,int b,const vector<int>&C){
    cout<<"block "<<n<<" "<<b;
    for(int c:C)cout<<" "<<c;
    cout<<"\n";
}
void consecutive_blocks(){
    bands::init();
    const int M=2*upper_n+upper_n/denominator+8192;
    vector<uint8_t> prime(M+1,1);
    prime[0]=prime[1]=0;
    for(int i=2;i<=M/i;++i)if(prime[i])for(int j=i*i;j<=M;j+=i)prime[j]=0;
    int nb[5]={},seen[5]={},largest=0;
    vector<int> primes={1,3,5,7};
    early::init();
    for(int n=lower_n;n<=upper_n;){
        int U=2*n+n/denominator;
        for(int i=0;i<4;++i){
            int &p=primes[i],r=2*i+1;
            if(p<=U){
                p=U+1+(r+8-(U+1)%8)%8;
                while(prime.at(p)==0)p+=8;
            }
            assert(p>U && p%8==r && prime.at(p));
        }
        vector<int> C=primes;
        sort(C.begin(),C.end());
        int last=int(min<long long>(upper_n,(1LL*C[0]*denominator-1)/(2*denominator+1)));
        for(int &p:C)p-=2*n;
        assert(n<=last && C.back()<=bands::MAXC && C.back()<=n/8);
        largest=max(largest,C.back());
        int code=0;
        if(C.front()>29){
            last=min(last,n+(C.front()-31)/2);
            assert(C.front()-2*(last-n)>=31);
            code=bands::test(n,last,C);
            if(!code){
                if(early::covers(n,last,last/denominator,C))code=3;
                else {print_open(n,last,C);code=4;}
            }
        }
        assert(2*last+last/denominator<2*n+C[0]);
        nb[code]++;seen[code]+=last-n+1;
        n=last+1;
    }
    cout<<"counts";
    for(int i=0;i<5;++i)cout<<" "<<nb[i]<<" "<<seen[i];
    cout<<" "<<largest<<"\n";
}
void detailed(){
    extra::readrows();
    string tag;
    int n,b,processed=0;
    while(cin>>tag){
        assert(tag=="block");
        cin>>n>>b;
        vector<int>C(4);
        for(int &c:C)cin>>c;
        assert(cin && n>=lower_n && n<=b && b<=upper_n && C.back()<=bands::MAXC);
        extra::Instance inst(n,b,denominator,C);
        if(!inst.covers())print_open(n,b,C);
        ++processed;
    }
    cout<<"processed "<<processed<<"\n";
}
int main(int argc,char**argv){
    assert(argc==2);
    string mode=argv[1];
    if(mode=="blocks")consecutive_blocks();
    else if(mode=="rays")detailed();
    else return 2;
    return 0;
}
