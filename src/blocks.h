// SPDX-License-Identifier: MIT
#pragma once
#include "classes.h"
#include <omp.h>
#include <bit>
#include <numeric>
#include <memory>
#include <cstring>
#include <random>
namespace Block {
constexpr T K=2520, R=40320, cap=K*R, stride=2560, W=stride/64, NW=W*R;
constexpr U tailMask=(1ULL<<(K%64))-1;
using Byte=uint8_t;
using Order=std::array<Byte,8>;
inline T sym(T i,T f){return square((f&4)?trans(i):i,f&3);}
inline U symBoard(U s,T f){return transform((f&4)?transpose4(s):s,f&3);}
inline bool red(T i){return i%4==0 || i/4==0 || i==10;}
inline T colour(T a){return (a^(a>>2))&1;}
inline T base(U b){
    T m=T(b&15)<<16;
    for(T i=1;i<16;++i)if(red(digit(b,i)))m|=1u<<i;
    return m;
}
inline T rotbase(T b,T f){
    T t=sym(b>>16,f)<<16;
    for(T i=1;i<16;++i)if((b>>i)&1)t|=1u<<sym(i,f);
    return t;
}
struct Index {
    T num;
    std::vector<Order> p;
    std::vector<Byte> signs;
    std::array<T,4096> first{},second{};
    std::array<T,256> firstRank{};
    explicit Index(int n){
        Order a{0,1,2,3,4,5,6,7};
        do{
            Byte sign=0;
            for(int i=0;i<n;++i)for(int j=0;j<i;++j)sign^=a[j]>a[i];
            T y=0,x=0;
            for(int i=0;i<4;++i)x|=T(a[i])<<(3*i);
            for(int i=4;i<8;++i)y|=T(a[i])<<(3*(i-4));
            T r=T(p.size());
            T size=n==8?24:6;
            first[x]=r-r%size;second[y]=r%size;
            signs.push_back(sign);p.push_back(a);
        }while(std::next_permutation(a.begin(),a.begin()+n));
        num=T(p.size());
        for(T i=0;i<num;++i)check(rank(p[i])==i && signs[i]!=signs[i^1]);
    }
    T rank(const Order& a)const{
        auto pack=[](const Byte* b)->T{return b[0]|(b[1]<<3)|(b[2]<<6)|(b[3]<<9);};
        return first[pack(a.data())]+second[pack(a.data()+4)];
    }
    // g_new[i] = labels[g_old[places[i]]].
    void make(const Order& places,const Order& labels,uint16_t* row, uint16_t* col)const{
        Order result{};
        for(T k=0;k<num;++k){
            auto& old=p[k];
            for(int i=0;i<8;++i)result[i]=labels[old[places[i]]];
            T v=rank(result);
            if(row)row[v]=uint16_t(k);
            else col[signs[v]*K+v/2]=uint16_t(k/2);
        }
    }
};
inline Index I(8),J(7);
struct Node {
    T key,flip,weight;
    Byte place[15]{},ord[16]{};
    T neighbor[4]{},orient[4]{};
    explicit Node(T k) : key(k),flip(colour(k>>16)),weight(1){
        int i=0,j=8;
        for(Byte x=1;x<16;++x){T n=((k>>x)&1)?j++:i++;place[n]=x;ord[x]=Byte(n);}
        check(i==8&&j==15);
        for(int a=0;a<15;++a)for(int b=0;b<a;++b)flip^=place[b]>place[a];
    }
    T seven(T r,T c)const{
        return 2*c+(flip^I.signs[r]^J.signs[2*c]);
    }
};
inline Node labels(base(id));
inline U unrank(const Node& v,T i){
    T r=i/stride,c=i%stride;
    check(c<K&&r<R);
    U b=v.key>>16;
    auto& p=I.p[r];auto& t=J.p[v.seven(r,c)];
    for(int j=0;j<15;++j)b|=U(labels.place[j<8?p[j]:8+t[j-8]])<<(4*v.place[j]);
    return b;
}
inline T encode(const Node& v,U b){
    Order p{},t{0,0,0,0,0,0,0,7};
    for(int j=0;j<8;++j)p[j]=labels.ord[digit(b,v.place[j])];
    for(int j=0;j<7;++j)t[j]=Byte(labels.ord[digit(b,v.place[j+8])]-8);
    return I.rank(p)*stride+J.rank(t)/2;
}
struct Graph {
    std::vector<Node> v;
    std::vector<T> canon,how;
    T start=0;
    Graph():canon(1<<20,~0u),how(1<<20,~0u){
        T weight[2]{},count[2]{};
        for(T m=0;m<16;++m)for(T a=2;a<65536;a+=2){
            T k=(m<<16)|a;
            if(_mm_popcnt_u32(a)!=7||canon[k]!=~0u)continue;
            T index=T(v.size());
            v.emplace_back(k);
            auto& node=v.back();
            node.flip^=labels.flip;
            node.weight=0;
            for(T f=0;f<8;++f){
                T z=rotbase(k,f);
                if(canon[z]==~0u){canon[z]=index;++node.weight;}
            }
            ++count[colour(m)];
            weight[colour(m)]+=node.weight;
        }
        for(T k=0;k<canon.size();++k)if(canon[k]!=~0u){
            for(T f=0;f<8;++f)if(rotbase(k,f)==v[canon[k]].key){how[k]=f;break;}
            check(how[k]<8);
        }
        for(auto& n:v)for(int d=0;d<4;++d){
            T k=base(move4(unrank(n,0),d));
            n.neighbor[d]=canon[k];n.orient[d]=how[k];
            check(canon[k]<v.size()&&how[k]<8);
        }
        start=canon[base(id)];
        check(v[start].key==base(id)&&unrank(v[start],0)==id);
        for(int a=0;a<2;++a){
            check(weight[a]==8*6435);
            std::cout<<"parity "<<a<<" blocks "<<count[a]<<" weighted "<<weight[a]<<" denseBytes "<<U(count[a])*NW*8<<"\n";
        }
    }
};
struct Edge {
    uint16_t row[R],col[2*K];
    // Dst is one of the boards sought. The matching predecessor is sym(move(dst,d), f).
    // row and col map the predecessor's compact indices to the destination.
    void build(const Node& dst,const Node& src,int d,T f){
        Order pos[2]{{},{0,0,0,0,0,0,0,7}},lab[2]{{},{0,0,0,0,0,0,0,7}};
        U moved=move4(id,d);
        for(T j=0;j<15;++j){
            T i=sym(j+1,f);
            T to=src.ord[i],from=dst.ord[digit(moved,j+1)];
            check(to/8==from/8);
            pos[to/8][to%8]=Byte(from%8);
            T y=labels.ord[sym(labels.place[j],f)];
            check(y/8==j/8);
            lab[j/8][j%8]=Byte(y%8);
        }
        I.make(pos[0],lab[0],row,nullptr);
        J.make(pos[1],lab[1],nullptr,col);
    }
    T map(const Node& src,T i)const{
        T r=i/stride,c=i%stride;
        return row[r]*stride+col[(I.signs[r]^src.flip)*K+c];
    }
};
inline void test(const Graph& g,int howmany){
    std::mt19937 rng(19);
    Edge e;
    for(int j=0;j<howmany;++j){
        auto& n=g.v[rng()%g.v.size()];
        int d=rng()%4;auto& s=g.v[n.neighbor[d]];
        e.build(n,s,d,n.orient[d]);
        for(int it=0;it<45;++it){
            T i=(rng()%R)*stride+rng()%K;
            U b=unrank(n,i);
            check(base(b)==n.key&&legal(b)&&encode(n,b)==i);
            U c=symBoard(move4(b,d),n.orient[d]);
            check(base(c)==s.key&&legal(c));
            T y=encode(s,c);
            check(unrank(s,y)==c&&e.map(s,y)==i);
        }
    }
    std::cout<<"edge checks "<<howmany*45<<" seconds "<<secs()<<std::endl;
}
}
