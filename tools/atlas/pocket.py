"""Memory-only reverse proposal. Zstandard never participates in the audit.

Pages contain no pointers. Each is immediately discarded by the proposer
after the backward step. Even a malicious nomination would have to pass a
fresh forward color check starting at every allowed root.
"""
from .pier import replace

ZIP = r'''
extern "C" size_t ZSTD_compressBound(size_t);
extern "C" unsigned ZSTD_isError(size_t);
extern "C" size_t ZSTD_compress(void*,size_t,const void*,size_t,int);
extern "C" size_t ZSTD_decompress(void*,size_t,const void*,size_t);
struct Frozen {
    vector<unsigned char> bytes;size_t n=0;
    template<class T>void transfer(vector<T> &v,bool write){
        static_assert(is_trivially_copyable_v<T>);
        if(write){
            n=v.size();size_t b=sizeof(T)*n;
            if(!n)return;
            bytes.resize(ZSTD_compressBound(b));
            auto r=ZSTD_compress(bytes.data(),bytes.size(),v.data(),b,1);
            req(!ZSTD_isError(r),"zstd encode");
            bytes.resize(r);bytes.shrink_to_fit();vector<T>().swap(v);
        }else{
            v.resize(n);
            if(!n)return;
            size_t b=sizeof(T)*n;
            req(ZSTD_decompress(v.data(),b,bytes.data(),bytes.size())==b,"zstd decode");
            vector<unsigned char>().swap(bytes);
        }
    }
};
array<array<Frozen,10>,202> rack;
void movePage(Layer &a,int d,bool w){
    auto &u=rack.at(d);int i=0;
    u[i++].transfer(a.plane,w);
    for(auto &h:a.edge){
        u[i++].transfer(h.start,w);u[i++].transfer(h.wide,w);u[i++].transfer(h.link.v,w);
    }
}
'''

def pack(s):
    s = replace(s, 'void finishArcs(size_t end){', ZIP + 'void finishArcs(size_t end){')
    s = replace(s, '        auto &z=dag[t];', '        auto &z=dag[t];movePage(z,t,false);')
    return replace(s, '    if(recordArcs)for(auto &z:here->edge)z.seal();',
                   '    if(recordArcs)movePage(*here,day,true);')


def transform(s, role, kind):
    """Choose optional splits and storage, never the physics."""
    if kind not in ("first", "second", "plain", "normal"):
        raise ValueError("unknown layer")
    if kind == "normal":
        return s
    if kind in ("first", "second"):
        # Keep the full mandatory tail of address(), not only its low bits.
        a = s.index("    if(day<=10){", s.index("K address("))
        b = s.index("    if((flags&1)", a)
        flag = ("if(day<=8)flags|=1;" if kind == "first"
                else "if(day<=15){flags|=7+8;}flags|=1;")
        s = s[:a] + "    (void)channel;" + flag + "\n" + s[b:]
    if role == "source":
        s = pack(s)
        if kind == "first":
            # Only the optional high byte of a stamp, not its cell id.
            s = replace(s, "v.push_back(StampL::take(x,y,q,a,i));",
                        "v.push_back(StampL::take(x,y,q,a,i&0));")
    return s
