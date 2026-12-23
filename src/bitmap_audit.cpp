// SPDX-License-Identifier: MIT
// Exercise the production packing and union code against pointwise images.
// Only the file-local entry point is renamed.
#define main unused_layers_main
#ifdef _MSC_VER
#pragma warning(push)
#pragma warning(disable:4715)
#endif
#include "layers.cpp"
#ifdef _MSC_VER
#pragma warning(pop)
#endif
#undef main

// Eight deterministic source blocks covering all branches of the encoder.
// The case at the boundary includes exactly cutoff set bits or holes.
bool present(T x,int branch){
    T z=(x/stride)*K+x%stride;
    // 65537 is coprime to the block capacity.
    T t=T((U(z)*65537+157)%cap);
    switch(branch){
    case 0:return false;
    case 1:return t<cutoff-1;
    case 2:return t<cutoff;
    case 3:return t<cap/2;
    case 4:return t>=cap/2-1;
    case 5:return t>=cutoff;
    case 6:return t>=cutoff-1;
    case 7:return true;
    default:check(false);return false;
    }
}
int main(int argc,char** argv){
    check(argc==2);
    Graph g;
    auto p=std::make_unique<Worker>(argv[1]);
    auto& w=*p;
    std::vector<U> answer(NW),raw(NW);
    std::mt19937 rng(265);
    int expected[]={1,1,2,2,2,2,3,3};
    for(int branch=0;branch<8;++branch){
        const auto& v=g.v[rng()%g.v.size()];
        T d=rng()%4;
        const auto& s=g.v[v.neighbor[d]];
        w.edge.build(v,s,d,v.orient[d]);
        std::fill(w.dst.begin(),w.dst.end(),0);
        std::fill(answer.begin(),answer.end(),0);
        for(T r=0;r<R;++r)for(T c=0;c<K;++c){
            T k=r*stride+c;
            if(present(k,branch)){
                w.dst[k/64]|=U(1)<<(k%64);
                T y=w.edge.map(s,k);
                answer[y/64]|=U(1)<<(y%64);
            }
        }
        raw=w.dst;
        auto pack=w.compress();
        check(pack.kind==T(expected[branch]));
        if(pack.kind==bitmap)w.input=w.dst;
        else{
            check(w.sparse.size()*sizeof(T)==length(pack));
            std::fill(w.input.begin(),w.input.end(),~U(0));
            if(!w.sparse.empty())
                std::memcpy(w.input.data(),w.sparse.data(),w.sparse.size()*sizeof(T));
            T j=0;
            for(T r=0;r<R;++r)for(T c=0;c<K;++c){
                T k=r*stride+c;
                if(bool((raw[k/64]>>(k%64))&1)!=(pack.kind==minusList)){
                    check(j<w.sparse.size() && w.sparse[j]==k);++j;
                }
            }
            check(j==w.sparse.size());
        }
        std::fill(w.dst.begin(),w.dst.end(),0);
        w.add(s,pack);
        check(w.dst==answer);
        for(T j=0;j<NW;++j){
            U x=(U(rng())<<32)|rng();
            w.dst[j]=x&maskFor(j%W);
            answer[j]|=w.dst[j];
        }
        w.add(s,pack);
        check(w.dst==answer);
        std::cout<<"PASS branch "<<branch<<" kind "<<pack.kind<<" count "<<pack.num<<std::endl;
    }
    std::cout<<"PASS 8 full-size block union tests in "<<secs()<<" seconds"<<std::endl;
}
