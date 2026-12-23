// SPDX-License-Identifier: MIT
// Standalone breadth-first check on ordinary 16-letter boards. No symmetry,
// group coordinates, move pruning, or rank tables. Unit costs throughout.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using u64=std::uint64_t;
using u32=std::uint32_t;
void require(bool b){if(!b) throw std::runtime_error("failed direct check");}
using Cells=std::array<int,16>;
u64 pack(const Cells& a){
    u64 k=0;
    for(int i=0;i<16;++i)k|=u64(a[i])<<(4*i);
    return k;
}
u64 read(std::string text){
    Cells a{};
    for(int i=0;i<16;++i)a[i]=text.at(i)-'A';
    u64 k=pack(a);
    std::sort(a.begin(),a.end());
    for(int i=0;i<16;++i)require(a[i]==i);
    return k;
}
std::array<u64,4> neighbours(u64 k){
    int a=0;
    Cells b;
    for(int i=0;i<16;++i){
        b[i]=int((k>>(4*i))&15);
        if(!b[i])a=i;
    }
    std::array<u64,4> output;
    for(int line=0;line<2;++line){
        int start=line?a%4:(a/4)*4, step=line?4:1;
        for(int dir=0;dir<2;++dir){
            Cells c=b;
            for(int i=0;i<4;++i)
                c[start+step*((i+(dir?3:1))%4)]=b[start+step*i];
            output[2*dir+line]=pack(c);
        }
    }
    return output;
}
struct Ball {
    u32 mask;
    std::vector<u64> board;
    std::vector<u32> paths;
    std::vector<unsigned char> distance;
    u32 locate(u64 x)const{
        // Hash collisions are resolved by comparing all 64 bits.
        u64 z=x*0x9e3779b97f4a7c15ULL;
        z=(z^(z>>32))*0xd6e8feb86659fd93ULL;
        u32 p=u32(z>>20)&mask;
        while(board[p] && board[p]!=x)p=(p+1)&mask;
        return p;
    }
    Ball(u64 s,u32 radius):mask((1u<<26)-1),
        board(mask+1),paths(mask+1),distance(mask+1){
        u32 a=locate(s);
        board[a]=s;paths[a]=1;
        std::vector<u32> current{a},next;
        u32 total=1;
        for(u32 d=1;d<=radius;++d){
            next.clear();
            for(u32 p:current){
                for(u64 x:neighbours(board[p])){
                    u32 q=locate(x);
                    if(!board[q]){
                        require(++total<=60000000);
                        board[q]=x;
                        distance[q]=static_cast<unsigned char>(d);
                        next.push_back(q);
                    }
                    if(distance[q]==d){
                        require(paths[p]<=std::numeric_limits<u32>::max()-paths[q]);
                        paths[q]+=paths[p];
                    }
                }
            }
            current.swap(next);
            std::cout<<"level "<<d<<" new "<<current.size()<<" total "<<total<<std::endl;
        }
    }
};
int main(int argc,char**argv){
    auto start=std::chrono::steady_clock::now();
    std::string target=argc>1?argv[1]:"LKJIHMFOBACDPENG";
    std::string solution=argc>2?argv[2]:"RRDRRURRDDLURULULDRDLDLLULURDLLUULDLURU";
    u64 home=read("ABCDEFGHIJKLMNOP"),hard=read(target),k=hard;
    require(solution.size()==39);
    for(char c:solution)k=neighbours(k).at(std::string("RDLU").find(c));
    require(k==home);
    Ball left(home,19),right(hard,19);
    u64 overlap=0,edges=0,words=0;
    for(u32 p=0;p<=right.mask;++p){
        u64 x=right.board[p];
        if(!x)continue;
        if(left.board[left.locate(x)])++overlap;
        if(right.distance[p]!=19)continue;
        for(auto y:neighbours(x)){
            u32 q=left.locate(y);
            if(!left.board[q])continue;
            require(left.distance[q]==19);
            ++edges;
            u64 val=u64(left.paths[q])*right.paths[p];
            require(val<=std::numeric_limits<u64>::max()-words);
            words+=val;
        }
    }
    std::cout<<"target "<<target<<" overlap "<<overlap<<" central_edges "<<edges
             <<" shortest_words "<<words<<" time "
             <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
    require(!overlap && words>0);
}
