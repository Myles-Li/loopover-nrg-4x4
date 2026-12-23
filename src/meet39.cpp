// SPDX-License-Identifier: MIT
// Absolute board encoding: hexadecimal digits in reading order (0=A).
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U = uint64_t;
using Clock = std::chrono::steady_clock;
constexpr U home=0x0123456789abcdefULL;
constexpr U target=0xba987c5e1023f4d6ULL;
constexpr char word[]="DLDRURDDRRULDRDRRURULURDRDLDRUULLDLLULL";
struct State { U b; int a; };
void check(bool ok) { if (!ok) throw std::runtime_error("check failed"); }
State slide(State s,int d){
    const int y=s.a/4,x=s.a%4;
    const U mask=(d&1)?0xf000f000f000f000ULL>>(4*x):0xffff000000000000ULL>>(16*y);
    const int stride=(d&1)?16:4;
    U z=s.b & mask;
    U w=d<2 ? (z>>stride)|(z<<(3*stride)) : (z<<stride)|(z>>(3*stride));
    int na=(d&1)?(4*((y+d)&3)+x):(4*y+((x+d+1)&3));
    return {(s.b & ~mask) | (w & mask),na};
}
State follow(int n){
    State s{home,0};
    for(int i=0;i<n;i++){
        int d=(int)std::string("RDLU").find(word[i]);
        check(d>=0 && d<4);
        State t=slide(s,d);
        check(slide(t,d^2).b==s.b && ((t.b>>(60-4*t.a))&15)==0);
        s=t;
    }
    return s;
}
// Every shortest path has a representative using R R or D D for a half-turn.
// The previous run has size 0, 1 or 2. A new run may use either sign.
void gen(State s,int left,int prev,int run,std::vector<U>& out){
    if(!(left&1))out.push_back(s.b);
    if(!left)return;
    for(int d=0;d<4;d++){
        bool same=run && ((prev^d)&1)==0;
        if(same && (run==2 || d!=prev || d>=2))continue;
        gen(slide(s,d),left-1,d,same?2:1,out);
    }
}
size_t capacity(int h){
    size_t p=1,q=2,total=(h%2==0);
    for(int i=1;i<=h;++i){
        if((i&1)==(h&1))total+=2*q;
        auto t=2*q+p;p=q;q=t;
    }
    return total;
}
std::vector<U> ball(State s,int h){
    std::vector<U> a;
    a.reserve(capacity(h));
    gen(s,h,0,0,a);
    check(a.size()==capacity(h));
    std::sort(a.begin(),a.end());
    const auto n=a.size();
    a.erase(std::unique(a.begin(),a.end()),a.end());
    U sum=0,x=0;
    for(U b:a){sum+=b;x^=b;}
    std::cout<<"start "<<std::hex<<s.b<<std::dec<<" words "<<n<<" distinct "<<a.size()
             <<" sum64 "<<std::hex<<sum<<" xor "<<x<<std::dec<<"\n";
    return a;
}
int main(int argc,char** argv){
    int h=argc==2?std::stoi(argv[1]):12;
    check(h>=2 && h<=18 && !(h&1));
    auto start=Clock::now();
    State t=follow(39);
    check(t.b==target && t.a==9);
    std::cout<<"half "<<h<<" target "<<std::hex<<t.b<<std::dec<<"\n";
    auto a=ball({home,0},h);
    auto b=ball({target,9},h+1);
    // Positive controls from each end, including the two central steps left at h=18, the other radius is 19.
    auto mid=follow(h);
    auto near=follow(38-h);
    check(std::binary_search(a.begin(),a.end(),mid.b));
    check(std::binary_search(b.begin(),b.end(),near.b));
    std::cout<<"prefix "<<std::hex<<mid.b<<" suffix "<<near.b<<std::dec<<" remaining "<<39-(2*h+1)<<"\n";
    size_t i=0,j=0,hits=0;
    while(i<a.size() && j<b.size()){
        if(a[i]<b[j])++i;
        else if(b[j]<a[i])++j;
        else { if(hits==0)std::cout<<"example "<<std::hex<<a[i]<<std::dec<<"\n";++hits;++i;++j; }
    }
    std::cout<<"intersection "<<hits<<" time_seconds "<<std::chrono::duration<double>(Clock::now()-start).count()<<"\n";
    return hits?2:0;
}
