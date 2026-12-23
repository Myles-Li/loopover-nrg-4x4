// SPDX-License-Identifier: MIT
#include "classes.h"
#include <omp.h>
#include <sstream>
#include <atomic>
// Code is 1 followed by 2-bit directions, first to last.
inline std::string expand(U w,bool undo){
    std::string s;
    while(w>1){s+=moves[(w&3)^(undo?2:0)];w>>=2;}
    if(!undo)std::reverse(s.begin(),s.end());
    return s;
}
struct Table{
    static constexpr T mask=(1u<<25)-1;
    std::vector<U> key,path;
    T distinct=0;
    Table():key(mask+1),path(mask+1){}
    T slot(U x)const{
        U z=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        z=(z^(z>>27))*0x94d049bb133111ebULL;
        T a=T(z^(z>>31))&mask;
        while(key[a]!=0&&key[a]!=x)a=(a+1)&mask;
        return a;
    }
    void fill(U b,int d,U w,int last,int repeat){
        if((d&1)==0){
            T a=slot(b);
            if(!key[a]){key[a]=b;path[a]=w;++distinct;}
            else if(w<path[a])path[a]=w;
        }
        if(!d)return;
        // Horizontal and vertical runs alternate. Half turns use the positive sign.
        for(int m=0;m<4;++m){
            if(repeat&&(m==(last^2)||(m==last&&(m>=2||repeat>=2))))continue;
            fill(move4(b,m),d-1,(w<<2)|m,m,m==last?2:1);
        }
    }
    bool find(U b,int d,U w,int last,int repeat,std::string& answer,U& probes)const{
        if(!(d&1)){
            ++probes;
            T a=slot(b);
            if(key[a]){
                answer=expand(path[a],false)+expand(w,true);
                return true;
            }
        }
        if(!d)return false;
        for(int m=0;m<4;++m){
            if(repeat&&(m==(last^2)||(m==last&&(m>=2||repeat>=2))))continue;
            if(find(move4(b,m),d-1,(w<<2)|m,m,m==last?2:1,answer,probes))return true;
        }
        return false;
    }
};
int main(int argc,char**argv){
    check(argc>=2);
    Table left;
    left.fill(id,18,1,-1,0);
    check(left.distinct==14747807);
    std::cout<<"even18 "<<left.distinct<<" seconds "<<secs()<<std::endl;
    std::ifstream input(argv[1]);
    std::string s;
    std::vector<U> boards;
    while(std::getline(input,s)){
        std::istringstream row(s);U u;std::string name;
        check(bool(row>>name>>u)&&legal(u)&&show(u)==name);
        boards.push_back(u);
    }
    check(!boards.empty());
    omp_set_num_threads(28);
    U total=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:total)
    for(int j=0;j<int(boards.size());++j){
        U u=boards[j],probes=0;
        bool odd=((u^(u>>2))&1);
        int cutoff=(argc>2?std::stoi(argv[2]):38);
        if(cutoff%2!=int(odd))--cutoff;
        std::string word;
        int at=cutoff;
        for(;at<=48;at+=2)if(left.find(u,at-18,1,-1,0,word,probes))break;
        check(!word.empty());
        U b=id;
        for(char m:word)b=move4(b,int(std::string(moves).find(m)));
        check(b==u);
        total+=probes;
        #pragma omp critical
        std::cout<<"hit "<<show(u)<<" "<<word<<" "<<word.size()<<" "<<cutoff<<" "<<at<<" "<<probes<<std::endl;
    }
    std::cout<<"solutions "<<boards.size()<<" probes "<<total<<" seconds "<<secs()<<std::endl;
}
