// SPDX-License-Identifier: MIT
// Exact parity balls. Only the two work files of this traversal are rotated.
#include "blocks.h"
#include <filesystem>
#include <sstream>
#include <mutex>
namespace fs=std::filesystem;
using namespace Block;
using List=std::vector<T>;
struct Rec { U offset=0; T kind=0,num=0,crc=0; };
constexpr T plusList=1, bitmap=2, minusList=3;
constexpr T cutoff=NW*2;
constexpr U sizeParity=5230697472000ULL;
constexpr U known[]={1ULL,4ULL,10ULL,24ULL,58ULL,140ULL,338ULL,816ULL,1970ULL,4756ULL,11442ULL,27456ULL,65794ULL,157460ULL,376386ULL,898656ULL,2143082ULL,5105212ULL,12148726ULL,28879492ULL,68575793ULL,162684696ULL,385572016ULL,912994164ULL,2159806867ULL,5103944964ULL,12045110914ULL,28366603900ULL,66546847650ULL};
inline U length(Rec a){
    if(a.kind==bitmap)return U(NW)*8;
    if(a.kind==plusList)return U(a.num)*4;
    if(a.kind==minusList)return U(cap-a.num)*4;
    check(false);return 0;
}
inline T crc(T id0,const void* data,U bytes){
    auto p=static_cast<const uint64_t*>(data);
    U z=id0;
    for(U i=0;i<bytes/8;++i)z=_mm_crc32_u64(z,p[i]);
    if(bytes&4){T tail;std::memcpy(&tail,p+bytes/8,4);z=_mm_crc32_u32(T(z),tail);}
    return T(z);
}
std::string fileFor(const std::string& dir,int n){
    if(n==25)return dir+"/../early25.bin";
    return dir+(n%2?"/odd.work":"/even.work");
}
std::string indexFor(const std::string& dir,int n){return dir+"/index"+std::to_string(n)+".txt";}
U tableTotal(const Graph& g,const std::vector<Rec>& list,int depth){
    U answer=0;
    for(T i=0;i<g.v.size();++i)if(colour(g.v[i].key>>16)==T(depth%2)){
        check(list[i].kind&&list[i].num<=cap);
        answer+=U(g.v[i].weight)*list[i].num;
    }
    return answer;
}
std::vector<Rec> load(const Graph& g,const std::string& dir,int depth,U& older){
    std::vector<Rec> list(g.v.size());
    auto name=fileFor(dir,depth);
    if(depth==25){
        std::ifstream a(name,std::ios::binary);
        check(bool(a));
        for(T j=0;j<list.size();++j){
            T count=0;
            check(bool(a.read(reinterpret_cast<char*>(&count),4)));
            if(count){
                check(count<cutoff&&colour(g.v[j].key>>16)==1);
                list[j]={static_cast<U>(a.tellg()),plusList,count,0};
                a.seekg(4*U(count),std::ios::cur);
            }
        }
        check(U(a.tellg())==fs::file_size(name)&&tableTotal(g,list,25)==6214697840ULL);
        older=2628702483ULL;
    }else{
        std::ifstream a(indexFor(dir,depth));
        int n;U total,bytes;
        check(bool(a>>n>>total>>older>>bytes)&&n==depth&&bytes==fs::file_size(name));
        for(T j=0;j<list.size();++j){
            T k;auto& x=list[j];
            check(bool(a>>k>>x.offset>>x.kind>>x.num>>x.crc)&&j==k);
        }
        std::string done;
        check(bool(a>>done)&&done=="COMMIT"&&tableTotal(g,list,n)==total);
    }
    return list;
}
inline U maskFor(T j){return j==W-1?tailMask:~U(0);}
template<class F> void scan(const U* data,bool negative,F fn){
    for(T i=0;i<R;++i){
        for(T j=0;j<W;++j){
            U z=*data++;
            if(negative)z^=maskFor(j);
            while(z){fn(i*stride+j*64+std::countr_zero(z));z&=z-1;}
        }
    }
}
struct Worker {
    std::ifstream in;
    std::vector<U> input,dst;
    List sparse;
    Edge edge;
    Worker(const std::string& file):in(file,std::ios::binary),input(NW),dst(NW){
        check(bool(in));sparse.reserve(cutoff);
    }
    void fetch(T i,Rec x,int depth){
        U len=length(x);
        check(len<=NW*8ULL);
        if(len){
            in.seekg(x.offset);
            check(bool(in.read(reinterpret_cast<char*>(input.data()),len)));
        }
        if(depth!=25)check(crc(i,input.data(),len)==x.crc);
    }
    void add(const Node& s,Rec x){
        if(x.kind==plusList){
            const T* p=reinterpret_cast<const T*>(input.data());
            for(T k=0;k<x.num;++k){
                T y=edge.map(s,p[k]);
                dst[y/64]|=U(1)<<(y%64);
            }
            return;
        }
        // Complement data are sorted point indices. A predecessor row is made
        // full except at its missing points, then unioned with the destination.
        const T* ids=reinterpret_cast<const T*>(input.data());
        T pos=0;
        const bool complement=x.num>cap/2;
        for(T r=0;r<R;++r){
            U* line=dst.data()+W*edge.row[r];
            const uint16_t* lookup=edge.col+(I.signs[r]^s.flip)*K;
            U scratch[W];
            U* dest=line;
            if(complement){
                std::fill_n(scratch,W,0);
                dest=scratch;
            }
            if(x.kind==minusList){
                while(pos<cap-x.num&&ids[pos]<(r+1)*stride){
                    T h=lookup[ids[pos++]-r*stride];
                    dest[h/64]|=U(1)<<(h%64);
                }
            }else{
                auto p=input.data()+W*r;
                for(T j=0;j<W;++j){
                    U z=p[j]^(complement?maskFor(j):0);
                    while(z){
                        T h=lookup[j*64+std::countr_zero(z)];
                        dest[h/64]|=U(1)<<(h%64);
                        z&=z-1;
                    }
                }
            }
            if(complement)for(T j=0;j<W;++j)line[j]|=scratch[j]^maskFor(j);
        }
        if(x.kind==minusList)check(pos==cap-x.num);
    }
    Rec compress(){
        T cnt=0;
        for(auto x:dst)cnt+=T(_mm_popcnt_u64(x));
        check(cnt<=cap);
        if(std::min(cnt,cap-cnt)>=cutoff)return {0,bitmap,cnt,0};
        sparse.clear();
        if(cnt!=0&&cnt!=cap)scan(dst.data(),cnt>cap/2,[&](T y){sparse.push_back(y);});
        check(sparse.size()==std::min(cnt,cap-cnt));
        return {0,cnt>cap/2?minusList:plusList,cnt,0};
    }
    // When all incoming lists are negative, intersect their images directly.
    Rec tail(const Graph& g,const Node& v,const std::vector<Rec>& prev,int depth){
        sparse.clear();
        for(int d=0;d<4;++d){
            T i=v.neighbor[d];auto x=prev[i];const auto& s=g.v[i];
            if(x.num==cap){sparse.clear();break;}
            fetch(i,x,depth);
            edge.build(v,s,d,v.orient[d]);
            const T* p=reinterpret_cast<const T*>(input.data());
            List tmp(cap-x.num);
            for(T j=0;j<tmp.size();++j)tmp[j]=edge.map(s,p[j]);
            std::sort(tmp.begin(),tmp.end());
            if(d==0)sparse.swap(tmp);
            else{
                List both;both.reserve(std::min(tmp.size(),sparse.size()));
                std::set_intersection(tmp.begin(),tmp.end(),sparse.begin(),sparse.end(),std::back_inserter(both));
                sparse.swap(both);
            }
            if(sparse.empty())break;
        }
        return {0,minusList,cap-T(sparse.size()),0};
    }
};
int main(int argc,char**argv){
    check(argc>=4);
    omp_set_num_threads(28);
    std::string dir=argv[1];
    int first=std::stoi(argv[2]),stop=std::stoi(argv[3]);
    check(first>=26&&stop<=48&&first<=stop);
    check(fs::is_directory(dir));
    if(first==26)check(!fs::exists(fileFor(dir,26))&&!fs::exists(fileFor(dir,27)));
    Graph g;test(g,90);
    U older=0;
    auto prev=load(g,dir,first-1,older);
    auto last=tableTotal(g,prev,first-1);
    std::cout<<"start "<<first<<" previous "<<last<<" older "<<older<<std::endl;
    for(int d=first;d<=stop;++d){
        double start=secs();
        auto name=fileFor(dir,d);
        check(!fs::exists(indexFor(dir,d)));
        auto disk=fs::space(dir);
        check(disk.available>120000000000ULL);
        std::ofstream data(name,std::ios::binary|std::ios::trunc);
        check(bool(data));
        std::vector<Rec> next(g.v.size());
        bool finalOnly=true;
        for(const auto& x:prev)if(x.kind>0&&x.kind!=minusList)finalOnly=false;
        T count=0;U bytes=0;
        std::mutex gate;
        #pragma omp parallel
        {
            auto w=std::make_unique<Worker>(fileFor(dir,d-1));
            #pragma omp for schedule(dynamic,2)
            for(int j=0;j<int(g.v.size());++j){
                const auto& v=g.v[j];
                if(colour(v.key>>16)!=T(d%2))continue;
                auto& res=next[j];
                if(finalOnly)res=w->tail(g,v,prev,d-1);
                else{
                    std::fill(w->dst.begin(),w->dst.end(),0);
                    for(int m=0;m<4;++m){
                        auto i=v.neighbor[m];auto x=prev[i];const auto& s=g.v[i];
                        check(x.kind);
                        w->fetch(i,x,d-1);
                        w->edge.build(v,s,m,v.orient[m]);
                        w->add(s,x);
                    }
                    res=w->compress();
                }
                auto buf=res.kind==bitmap?static_cast<const void*>(w->dst.data()):static_cast<const void*>(w->sparse.data());
                U len=length(res);
                res.crc=crc(j,buf,len);
                std::lock_guard<std::mutex> lock(gate);
                res.offset=bytes;
                if(len)check(bool(data.write(static_cast<const char*>(buf),len)));
                bytes+=len;
                if(++count%1000==0)std::cout<<"progress "<<d<<" blocks "<<count<<" bytes "<<bytes<<" sec "<<secs()-start<<std::endl;
            }
        }
        data.close();check(bool(data)&&bytes==fs::file_size(name));
        if(d>=35&&bytes<100000000ULL)check(fs::copy_file(name,dir+"/tail"+std::to_string(d)+".bin"));
        U total=tableTotal(g,next,d);
        check(total>=older&&total<=sizeParity);
        U layer=total-older;
        if(d<=28)check(layer==known[d]);
        std::ofstream ix(indexFor(dir,d));
        ix<<d<<" "<<total<<" "<<last<<" "<<bytes<<"\n";
        for(T k=0;k<next.size();++k){
            auto& x=next[k];
            ix<<k<<" "<<x.offset<<" "<<x.kind<<" "<<x.num<<" "<<x.crc<<"\n";
        }
        ix<<"COMMIT\n";ix.close();check(bool(ix));
        std::cout<<"depth "<<d<<" layer "<<layer<<" cumulative "<<total<<" missing "<<sizeParity-total
                 <<" storedBytes "<<bytes<<" sec "<<secs()-start<<" elapsed "<<secs()<<std::endl;
        if(total==sizeParity){
            std::cout<<"first full parity "<<d<<" proposed diameter "<<d+1<<" far count "<<sizeParity-last<<std::endl;
            break;
        }
        older=last;last=total;prev.swap(next);
    }
    return 0;
}
