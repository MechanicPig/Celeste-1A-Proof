// Chart indexed by remaining paid movements; all motor phases and follow ages.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <vector>
using namespace std;
struct ArcG { int to, rise, platform, follow, guard, cap, step, dy, limit; };
constexpr int Z=547000,S=31*13*144,T=48;
int main(int argc,char**argv){
    if(argc!=4)return 1;
    ifstream f(argv[1],ios::binary);
    if(!f.good())return 2;
    vector<int> at{0};vector<ArcG> e;
    for(int k=0;k<S;k++){
        ArcG a;
        while(true){
            if(!f.read((char*)&a,sizeof(a)))return 3;
            if(a.to==-1)break;
            if(a.to<0||a.to>=S)return 4;
            e.push_back(a);
        }
        if(at.back()==int(e.size()))return 5;
        at.push_back(int(e.size()));
    }
    if(f.peek()!=EOF)return 6;
    vector<int> p(S*(T+1),Z);
    if(atoi(argv[3])){
        ifstream y(argv[2],ios::binary);
        if(!y.read((char*)p.data(),p.size()*4)||y.peek()!=EOF)return 7;
        for(int t=0;t<=T;t++){
            for(int i=0;i<S;i++){
                int h=p[t*S+i];
                if(h<=0||h>Z)return 8;
                if(t==0||h==1)continue;
                for(int j=at[i];j<at[i+1];j++){
                    const auto &a=e[j];
                    int d=max(h-1,min(h-1+a.rise,a.platform));
                    if(d<a.guard)continue;
                    int r=min(d,a.cap)+a.follow;
                    if(r>=a.step&&min(r+a.dy,a.limit)>=p[(t-1)*S+a.to]){
                        cerr<<"debt "<<t<<' '<<i<<' '<<j<<'\n';return 9;
                    }
                }
            }
        }
        cout<<"safe "<<T<<' '<<S<<' '<<e.size()<<endl;
        return 0;
    }
    for(int t=1;t<=T;t++)for(int i=0;i<S;i++){
        auto& u=p[t*S+i];
        for(int j=at[i];j<at[i+1];j++){
            const auto &a=e[j];
            int val=p[(t-1)*S+a.to];
            if(val>a.limit)continue;
            int g=max(val-a.dy,a.step)-a.follow;
            if(g>a.cap)continue;
            int direct=max(g,a.guard);
            u=min(u,max(1,direct<=a.platform?direct-a.rise:direct));
        }
    }
    ofstream y(argv[2],ios::binary);
    y.write((char*)p.data(),p.size()*4);
    cout<<"wrote "<<T<<' '<<S<<' '<<e.size()<<endl;
    return !y.good();
}
