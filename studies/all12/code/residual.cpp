// Compile this as a separate program. Given the attached sharp.txt, check
// independently that each is a distinct minimum representative of case 3.
#define main verify_all_permutations
#include "verify.cpp"
#undef main
#include <sstream>
#include <set>
#include <fstream>
#include <string>
int main(){
  init();
  set<Perm> seen;
  int total=0;
  ifstream input("sharp.txt");string line;
  while(getline(input,line)){
    istringstream record(line);string code;record>>code;
    check(code.size()==12);Perm p;
    int mask=0;
    for(int i=0;i<12;i++){
      int a=code[i]>='a'?code[i]-'a'+10:code[i]-'0';
      check(a>=0&&a<12);p[i]=a;mask|=1<<a;
    }
    check(mask==4095&&seen.insert(p).second);
    int n=representative(p);
    check(n>0&&classify(p)==3);
    total+=n;
  }
  check(seen.size()==13526&&total==107546);
  cout<<"PASS "<<seen.size()<<" representatives, "<<total<<" sharp cases.\n";
  return 0;
}
