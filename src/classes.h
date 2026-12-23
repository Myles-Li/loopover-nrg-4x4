// SPDX-License-Identifier: MIT
#pragma once
#include <array>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <stdexcept>
#include <immintrin.h>
using U=uint64_t;
using T=uint32_t;
using Clock=std::chrono::steady_clock;
inline auto started=Clock::now();
inline double secs(){return std::chrono::duration<double>(Clock::now()-started).count();}
inline void verify_check(bool ok,const char* expr,int line){if(!ok){std::cerr<<"assertion failed: "<<expr<<" line "<<line<<std::endl;std::exit(3);}}
#define check(e) verify_check(bool(e),#e,__LINE__)
constexpr U id=0xfedcba9876543210ULL;
constexpr T N=63063000;
constexpr T root=0xffaa5500u;
constexpr char moves[]="RDLU";
inline T trans(T i){return (i%4)*4+i/4;}
inline T neg(T i){return ((4-i%4)%4)+4*((4-i/4)%4);}
inline T square(T i,T f){return ((f&1)?((4-i%4)%4):i%4)+4*((f&2)?((4-i/4)%4):i/4);}
inline T digit(U b,T i){return (b>>(4*i))&15;}
inline T pairat(T b,T i){return (b>>(2*i))&3;}
inline T pairmove(T s,int d){
    const T x=s&3;
    if(d==0)return (s&255)|((s&0xfcfcfc00u)>>2)|((s&0x03030300u)<<6);
    if(d==2)return (s&255)|((s&0x3f3f3f00u)<<2)|((s&0xc0c0c000u)>>6);
    if(d==1)return (s&0x03030300u)|((s&0xfcfcfc00u)>>8)|((s&0xfcu)<<24)|((x+1)&3);
    return (s&0x03030300u)|((s&0xfcfcfcu)<<8)|((s&0xfc000000u)>>24)|((x+3)&3);
}
inline U move4(U s,int d){
    T mark=s&15;
    if(d==0)return (s&0xfffcULL)|((mark+1)&3)|((s&0xfff0fff0fff00000ULL)>>4)|((s&0x000f000f000f0000ULL)<<12);
    if(d==2)return (s&0xfffcULL)|((mark+3)&3)|((s&0x0fff0fff0fff0000ULL)<<4)|((s&0xf000f000f0000000ULL)>>12);
    if(d==1)return (s&0x000f000f000f0000ULL)|((s&0xfff0fff0fff00000ULL)>>16)|((s&0xfff0ULL)<<48)|((mark+4)&15);
    return (s&0x000f000f000f0000ULL)|((s&0xfff0fff0fff0ULL)<<16)|((s&0xfff0000000000000ULL)>>48)|((mark+12)&15);
}
inline T rows(U b){return static_cast<T>(_pext_u64(b,0xccccccccccccccccULL));}
inline U invert(U b){
    U t=neg(b&15);
    for(T i=1;i<16;++i)t|=U(i)<<(4*digit(b,i));
    return t;
}
inline U transpose4(U b){
    U t=0;
    for(T i=0;i<16;++i)t|=U(trans(digit(b,i)))<<(4*trans(i));
    return t;
}
inline U transform(U b,T f){
    U t=0;
    for(T i=0;i<16;++i)t|=U(square(digit(b,i),f))<<(4*square(i,f));
    return t;
}
inline std::string show(U b){
    std::string s(16,'A');
    for(T i=1;i<16;++i)s[((i/4+(b&15)/4)%4)*4+(i+(b&3))%4]=char('A'+digit(b,i));
    return s;
}
inline bool legal(U b){
    T par=((b>>2)^b)&1;
    for(T i=1;i<16;++i)for(T j=1;j<i;++j)par^=(digit(b,j)>digit(b,i));
    return !par;
}
// A row key has y at digit 0 and the 15 destination-row colours elsewhere.
// Split after digit 7. Each allowed first half fixes the colour counts in the second.
struct Rank{
    T offset[65536]{},low[65536]{};
    static T count(T s,int n){
        T h=0;
        for(int i=0;i<n;++i){h+=1u<<(4*(s&3));s>>=2;}
        return h;
    }
    Rank(){
        std::vector<T> freq(65536,0);
        for(T b=0;b<65536;++b)low[b]=freq[count(b,8)]++;
        T total=0;
        for(T a=0;a<65536;++a){
            auto c=count(a>>2,7);
            offset[a]=total;
            if((c&15)<=3&&((c>>4)&15)<=4&&((c>>8)&15)<=4&&(c>>12)<=4)total+=freq[0x4443-c];
        }
        check(total==N);
    }
    T operator()(T s)const{return offset[s&65535]+low[s>>16];}
};
inline Rank rankQ;
inline std::vector<uint8_t> readtable(){
    std::vector<uint8_t> tab(N);
    std::ifstream f("checkpoints/rows.bin",std::ios::binary);
    check(bool(f.read(reinterpret_cast<char*>(tab.data()),N))&&f.peek()==EOF);
    return tab;
}
