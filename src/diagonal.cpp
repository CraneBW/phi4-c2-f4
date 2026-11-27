// Exact Fourier projection of one balanced coefficient over an auxiliary prime field.
// This is independent of the graph point counter and of finite-field extensions of p.
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

using U = std::uint32_t;
using Wide = std::uint64_t;
using Exp = std::vector<int>;

// Montgomery representation a*2^32 mod m, with m an odd prime smaller than 2^30.
struct Ring {
    U mod, inverse, one;
    explicit Ring(U m) : mod(m), inverse(1), one((Wide(1)<<32)%m) {
        for(int k=0;k<5;++k) inverse*=2-m*inverse;
        inverse=-inverse;
    }
    U add(U a,U b) const { U c=a+b; return c>=mod?c-mod:c; }
    U mul(U a,U b) const {
        Wide t=Wide(a)*b;
        U h=(t+Wide(U(t)*inverse)*mod)>>32;
        return h>=mod?h-mod:h;
    }
    U lift(U a) const { return (Wide(a)*one)%mod; }
    U power(U a,U k) const {
        U b=one;
        while(k) { if(k&1) b=mul(b,a); k>>=1; a=mul(a,a); }
        return b;
    }
};
struct Layer {
    std::vector<U> values;
    std::vector<std::array<int,3>> source;
};

struct Projector {
    Ring ring;
    int n,r,L;
    std::vector<U> root, weights;
    std::vector<Layer> layers;
    Projector(U m,U g,int vars,int k,std::map<Exp,U> parts)
        : ring(m),n(vars),r(k),L(k+1),root(L+1),weights(r/2+1),layers(n) {
        root[0]=ring.one;
        for(int i=1;i<=L;++i) root[i]=ring.mul(root[i-1],ring.lift(g));
        if(root[L]!=ring.one) throw std::invalid_argument("invalid root");
        weights[0]=ring.one;
        for(int j=1;j<=r/2;++j) {
            U a=ring.lift((r-2*j+2)*(r-2*j+1)), b=ring.lift(j*j);
            weights[j]=ring.mul(weights[j-1],ring.mul(a,ring.power(b,m-2)));
        }
        std::vector<Exp> exps;
        for(auto& [e,c]:parts) {exps.push_back(e); layers[0].values.push_back(ring.lift(c));}
        for(int i=0;i<n;++i) {
            auto& layer=layers[i];
            int zero=layer.values.size();
            layer.values.push_back(0);
            std::map<Exp,std::array<int,3>> labels;
            for(std::size_t j=0;j<exps.size();++j) {
                Exp tail(exps[j].begin()+1,exps[j].end());
                auto it=labels.try_emplace(tail,std::array<int,3>{zero,zero,zero}).first;
                it->second.at(exps[j][0])=j;
            }
            exps.clear();
            for(auto& [e,indices]:labels) {exps.push_back(e); layer.source.push_back(indices);}
            if(i+1<n) layers[i+1].values.resize(labels.size());
        }
    }
    U project(int i) {
        auto& layer=layers[i];
        auto& v=layer.values;
        if(i+1==n) {
            auto [c,b,a]=layer.source.at(0);
            U ac=ring.mul(v[a],v[c]), b2=ring.mul(v[b],v[b]);
            U sum=weights[0], acpow=ring.one;
            for(int j=1;j<=r/2;++j) {
                acpow=ring.mul(acpow,ac);
                sum=ring.add(ring.mul(sum,b2),ring.mul(weights[j],acpow));
            }
            return r%2 ? ring.mul(sum,v[b]) : sum;
        }
        U sum=0;
        for(int x=0;x<L;++x) {
            auto& target=layers[i+1].values;
            for(std::size_t j=0;j<layer.source.size();++j) {
                auto [c,b,a]=layer.source[j];
                target[j]=ring.add(v[b],ring.add(ring.mul(v[c],root[L-x]),ring.mul(v[a],root[x])));
            }
            sum=ring.add(sum,project(i+1));
        }
        return sum;
    }
};

int main(){
    U m,g; int n,r,t;
    while(std::cin>>m>>g>>n>>r>>t) {
        // The final coordinate is one by homogeneity; the remaining last coordinate
        // is extracted analytically. All earlier coordinates use Fourier projection.
        std::map<Exp,U> parts;
        for(int k=0;k<t;++k) {
            U c; std::cin>>c;
            Exp e(n); for(auto& a:e) std::cin>>a;
            e.pop_back();
            parts[e]=(parts[e]+c)%m;
        }
        Projector pr(m,g,n-1,r,parts);
        U scale=pr.ring.power(pr.ring.lift(r+1),n-2);
        U value=pr.ring.mul(pr.project(0),pr.ring.power(scale,m-2));
        std::cout<<pr.ring.mul(value,1)<<'\n';
    }
}
