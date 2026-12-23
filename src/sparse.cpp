// SPDX-License-Identifier: MIT
#include "blocks.h"
using namespace Block;
using List=std::vector<T>;
constexpr auto table=std::array<U,29>{1ULL,4ULL,10ULL,24ULL,58ULL,140ULL,338ULL,816ULL,1970ULL,4756ULL,11442ULL,27456ULL,65794ULL,157460ULL,376386ULL,898656ULL,2143082ULL,5105212ULL,12148726ULL,28879492ULL,68575793ULL,162684696ULL,385572016ULL,912994164ULL,2159806867ULL,5103944964ULL,12045110914ULL,28366603900ULL,66546847650ULL};
template<class F> void eachbit(const std::vector<U>& out,F visit){
    for(T j=0;j<NW;++j){
        U x=out[j];
        while(x){
            visit(64*j+std::countr_zero(x));
            x&=x-1;
        }
    }
}
int main(int argc,char**argv){
    check(argc>=2);
    omp_set_num_threads(28);
    int stop=std::stoi(argv[1]);
    check(stop<=25);
    Graph graph;
    test(graph,120);
    std::vector<List> now(graph.v.size()),next(graph.v.size());
    now[graph.start]={0};
    U prev[2]{1,0};
    for(int depth=1;depth<=stop;++depth){
        U total=0,stored=0,nonempty=0;
        double start=secs();
        #pragma omp parallel reduction(+:total,stored,nonempty)
        {
            std::vector<U> temp;
            Edge e;
            #pragma omp for schedule(dynamic,8)
            for(int j=0;j<int(graph.v.size());++j){
                const auto& v=graph.v[j];
                if(colour(v.key>>16)!=T(depth%2))continue;
                auto& a=next[j];
                size_t len=0;
                for(auto n:v.neighbor)len+=now[n].size();
                if(!len)continue;
                ++nonempty;
                bool sparse=len<60000;
                if(sparse)a.reserve(len);
                else {temp.resize(NW);std::fill(temp.begin(),temp.end(),0);}
                for(int d=0;d<4;++d){
                    T n=v.neighbor[d];
                    if(now[n].empty())continue;
                    auto& u=graph.v[n];
                    e.build(v,u,d,v.orient[d]);
                    if(sparse){
                        for(T x:now[n])a.push_back(e.map(u,x));
                    }else{
                        for(T x:now[n]){
                            T y=e.map(u,x);temp[y/64]|=U(1)<<(y%64);
                        }
                    }
                }
                if(sparse){
                    std::sort(a.begin(),a.end());a.erase(std::unique(a.begin(),a.end()),a.end());
                    a.shrink_to_fit();
                }else{
                    T count=0;for(U x:temp)count+=T(_mm_popcnt_u64(x));
                    a.reserve(count);
                    eachbit(temp,[&](T y){a.push_back(y);});
                }
                total+=v.weight*U(a.size());
                stored+=a.size();
            }
        }
        U layer=total-prev[depth%2];
        std::cout<<"depth "<<depth<<" layer "<<layer<<" cumulative "<<total<<" stored "<<stored
                 <<" blocks "<<nonempty<<" seconds "<<secs()-start<<" elapsed "<<secs()<<std::endl;
        check(layer==table[depth]);prev[depth%2]=total;
        now.swap(next);
        for(auto& s:next)List{}.swap(s);
    }
    if(argc>2){
        check(!std::ifstream(argv[2],std::ios::binary));
        std::ofstream out(argv[2],std::ios::binary);
        for(const auto& a:now){
            T count=T(a.size());
            out.write(reinterpret_cast<const char*>(&count),4);
            if(count)out.write(reinterpret_cast<const char*>(a.data()),4*count);
        }
        out.close();check(bool(out));
        std::cout<<"checkpoint "<<argv[2]<<" elapsed "<<secs()<<std::endl;
    }
}
