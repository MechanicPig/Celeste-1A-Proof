"""Retain the same reverse graph, one dated layer in memory at a time.

No wall time or continuation from a partly written spool enters a proof.
Use a filesystem supporting anonymous temporary files in the work directory.
"""
from .pier import replace

LAYER = r'''struct LedgerSpool{
    FILE *f=nullptr;
    vector<long> offset;
    long total=0;
    LedgerSpool()=default;
    template<typename T>void page(vector<T>& v,bool store){
        static_assert(is_trivially_copyable_v<T>);
        unsigned n=v.size();
        if(store){
            req(v.size()==n&&fwrite(&n,4,1,f)==1,"write layer width");
            if(n)req(fwrite(v.data(),sizeof(T),n,f)==n,"store");
            vector<T>().swap(v);
        }else{
            req(fread(&n,4,1,f)==1,"read layer width");
            v.resize(n);
            if(n)req(fread(v.data(),sizeof(T),n,f)==n,"restore");
        }
    }
    void pass(Layer& z,int d,bool store){
        if(store){
            if(!f){
                int fd=open(".",O_TMPFILE|O_RDWR,0600);
                req(fd>=0,"anonymous spool");
                f=fdopen(fd,"w+b");req(f!=nullptr,"spool");
                offset.resize(stopAt+1);
            }
            long p=ftell(f);req(p>=0,"tell");offset.at(d)=p;
        }else{
            req(f&&fseek(f,offset.at(d),SEEK_SET)==0,"seek spool");
        }
        page(z.plane,store);
        for(auto& u:z.edge){
            page(u.start,store);page(u.wide,store);page(u.link.v,store);
        }
        auto end=ftell(f);
        if(store){
            total=end;
            req(fflush(f)==0,"flush failed");
            if(d==stopAt)cerr<<"spool bytes "<<total<<endl;
        }else{
            req(end==(d==stopAt?total:offset.at(d+1)),"layer width drift");
        }
    }
    ~LedgerSpool(){if(f)fclose(f);}
} spool;
'''


def stream(s):
    s=replace(s,'void finishArcs(size_t end){',LAYER+'void finishArcs(size_t end){')
    s=replace(s,'        auto &z=dag[t];','        auto &z=dag[t];spool.pass(z,t,false);')
    s=replace(s,'    if(recordArcs)for(auto &z:here->edge)z.seal();','    if(recordArcs)spool.pass(*here,day,true);')
    return '#include <fcntl.h>\n#include <cstdio>\n'+s
