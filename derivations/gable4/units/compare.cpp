// Compare the entire multiset, not just a polynomial or a sorted hash.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
using Input=array<uint32_t,16>;
vector<Input> load(const char* name){
    ifstream f(name,ios::binary|ios::ate);
    auto n=long(f.tellg());
    if(n<=0||n%64||n>=2000000000)exit(4);
    vector<Input> v(n/64);
    f.seekg(0);if(!f.read((char*)v.data(),n))exit(5);
    if(f.peek()!=EOF)exit(6);
    for(size_t i=0;i<v.size();i++){
        if(i&&v[i-1][0]>v[i][0])exit(7);
        if(v[i][1]>=320||v[i][2]>=196||v[i][3]>9)exit(8);
    }
    sort(v.begin(),v.end());return v;
}
int main(int n,char **v){
    if(n!=3)return 1;
    auto p=load(v[1]),q=load(v[2]);
    if(p!=q)return 2;
    cout<<"same "<<p.size()<<'\n';
}
