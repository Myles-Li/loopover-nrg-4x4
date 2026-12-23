// SPDX-License-Identifier: MIT
// Cross-check the compact action of every block edge without using move4, rows,
// the rank lookup tables or a sample of boards for the permutation comparisons.
#include "blocks.h"
using namespace Block;
using A=std::array<int,16>;
int mod(int i){return (i%4+4)%4;}
int at(int y,int x){return mod(y)*4+mod(x);}
int isred(int x){
    const int listed[]={1,2,3,4,8,10,12};
    for(int i:listed)if(i==x)return 1;
    return 0;
}
int iso(int i,int f){
    int r=i/4,c=i%4;
    if(f>=4)std::swap(r,c);
    return at((f&2)?-r:r,(f&1)?-c:c);
}
T equiv(T key,int f){
    T y=T(iso(key>>16,f))<<16;
    for(int i=1;i<16;++i)if(key&(1u<<i))y|=1u<<iso(i,f);
    return y;
}
int sign(const A& board){
    int z=0;
    for(int i=0;i<16;++i)for(int j=0;j<i;++j)z^=board[j]>board[i];
    return z;
}
void absolute_edge(const Graph& g,int k,int d,Edge& e){
    auto& dst=g.v[k];auto& src=g.v[dst.neighbor[d]];
    int f=dst.orient[d];
    e.build(dst,src,d,f);
    int a=dst.key>>16,y=a/4,x=a%4;
    int dy[]={0,1,0,-1},dx[]={1,0,-1,0};
    int cy=y+dy[d],cx=x+dx[d];
    check(T(iso(at(cy,cx),f))==src.key>>16);
    A slot{},idx{},label{},newpos{},newlab{};
    int u=0,v=8;
    for(int t=1;t<16;++t){
        if(isred(t))label[t]=v++;else label[t]=u++;
        check(label[t]==labels.ord[t]);
        int absR=mod(y+t/4),absC=mod(x+t%4);
        int newR=absR+(absC==x?dy[d]:0);
        int newC=absC+(absR==y?dx[d]:0);
        slot[t]=iso(at(newR-cy,newC-cx),f);
        check(slot[t]&&((dst.key>>t)&1)==((src.key>>slot[t])&1));
    }
    A test0{},test1{};
    for(int j=0;j<15;++j){
        int a1=src.ord[slot[dst.place[j]]];
        int a2=label[iso(labels.place[j],f)];
        check(a1/8==j/8&&a2/8==j/8);
        newpos[j]=a1%8;newlab[j]=a2%8;
        test0[dst.place[j]]=labels.place[j];
        test1[src.place[j]]=labels.place[j];
    }
    check(T(sign(test0)^mod(y+x)%2)==dst.flip);
    check(T(sign(test1)^mod(cy+cx)%2)==src.flip);
    // Compare all 8! orders. Their signs change by a constant independent of rank.
    T delta=I.signs[e.row[0]]^I.signs[0];
    for(T r=0;r<R;++r){
        T dest=e.row[r];check(dest<R);
        check(T(I.signs[dest]^I.signs[r])==delta);
        auto& before=I.p[dest];auto& after=I.p[r];
        for(int j=0;j<8;++j)check(after[newpos[j]]==newlab[before[j]]);
    }
    // Compare all 7! orders, including the suppressed sign bit.
    for(T c=0;c<2*K;++c){
        T srcSign=J.signs[c],destSign=srcSign^src.flip^dst.flip^delta;
        T code=e.col[srcSign*K+c/2];check(code<K);
        T dest=2*code+T(J.signs[2*code]!=destSign);
        auto& before=J.p[dest];auto& after=J.p[c];
        for(int j=0;j<7;++j)check(after[newpos[8+j]]==newlab[8+before[j]]);
    }
}
void ordercheck(int n,const Index& ref){
    Order a{0,1,2,3,4,5,6,7};
    T k=0;
    do{
        int pos[8]{},sgn=0;
        for(int j=0;j<n;++j)if(!pos[j]){
            sgn^=1;for(int t=j;!pos[t];t=a[t]){pos[t]=1;sgn^=1;}
        }
        check(a==ref.p[k]&&sgn==ref.signs[k]);++k;
    }while(std::next_permutation(a.begin(),a.begin()+n));
    check(k==ref.num);
}
int main(int argc,char**argv){
    omp_set_num_threads(argc>1?std::stoi(argv[1]):4);
    Graph g;
    ordercheck(7,J);ordercheck(8,I);
    std::vector<T> weights(g.v.size(),0);
    for(T x=0;x<(1<<20);x+=2){
        if(std::popcount(x&65535)!=7)continue;
        T rep=x;
        for(int f=0;f<8;++f)rep=std::min(rep,equiv(x,f));
        T k=g.canon[x];check(k<g.v.size()&&g.v[k].key==rep);
        ++weights[k];
    }
    for(T i=0;i<weights.size();++i)check(weights[i]==g.v[i].weight);
    std::cout<<"orbit and sign tests passed "<<weights.size()<<" representatives"<<std::endl;
    #pragma omp parallel
    {
        Edge e;
        #pragma omp for schedule(static)
        for(int j=0;j<int(g.v.size());++j)for(int d=0;d<4;++d)absolute_edge(g,j,d,e);
    }
    std::cout<<"PASS edges "<<g.v.size()*4<<" factor checks "<<g.v.size()*4*(R+2*K)
             <<" seconds "<<secs()<<std::endl;
}
