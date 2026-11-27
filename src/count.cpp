// Exact affine point counts for integer homogeneous polynomials of individual degree <= 2.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = std::uint8_t;
using Count = unsigned __int128;
using Powers = std::vector<int>;

struct Field {
    int q, p, degree;
    Byte add[32][32]{}, mul[32][32]{}, roots[32][32][32]{};
    explicit Field(int size) : q(size), p(size), degree(1) {
        std::vector<int> modulus;
        switch (q) {
            case 4: p=2; modulus={1,1}; break;
            case 8: p=2; modulus={1,1,0}; break;
            case 16: p=2; modulus={1,1,0,0}; break;
            case 9: p=3; modulus={1,0}; break;
            case 27: p=3; modulus={1,2,0}; break;
            case 25: p=5; modulus={2,0}; break;
            default:
                if (q<2 || q>=32) throw std::invalid_argument("unsupported order");
                for (int d=2; d*d<=q; ++d)
                    if (q%d==0) throw std::invalid_argument("unsupported order");
        }
        if (!modulus.empty()) degree=static_cast<int>(modulus.size());
        for (int u=0; u<q; ++u) for (int v=0; v<q; ++v) {
            std::array<int,8> a{}, b{}, c{};
            int x=u,y=v, place=1, sum=0;
            for (int j=0;j<degree;++j) {
                a[j]=x%p; b[j]=y%p; x/=p; y/=p;
                sum+=place*((a[j]+b[j])%p); place*=p;
            }
            add[u][v]=sum;
            for (int i=0;i<degree;++i) for(int j=0;j<degree;++j) c[i+j]+=a[i]*b[j];
            for(int k=2*degree-2;k>=degree;--k)
                for(int j=0;j<degree;++j) c[k-degree+j]-=c[k]*modulus[j];
            int value=0;
            for(int j=degree-1;j>=0;--j) value=p*value+(c[j]%p+p)%p;
            mul[u][v]=value;
        }
        for(int a=0;a<q;++a) for(int b=0;b<q;++b) for(int c=0;c<q;++c)
            for(int x=0;x<q;++x)
                roots[a][b][c] += (add[mul[add[mul[a][x]][b]][x]][c]==0);
    }
};

// Each suffix monomial has at most three contributing coefficients from the preceding level.
struct Level {
    std::vector<std::array<int,3>> indices;
    std::vector<Byte> values;
};

struct Counter {
    Field field;
    int n;
    std::vector<Level> levels;
    Counter(int q, int vars, std::vector<Powers> powers, std::vector<Byte> coeffs)
        : field(q), n(vars), levels(n+1) {
        levels[0].values=std::move(coeffs);
        for(int i=0;i<n;++i) {
            std::map<Powers,std::array<int,3>> groups;
            auto& current=levels[i];
            int zero=current.values.size();
            current.values.push_back(0);
            for(std::size_t k=0;k<powers.size();++k) {
                Powers tail(powers[k].begin()+1,powers[k].end());
                auto [it, inserted]=groups.try_emplace(tail, std::array<int,3>{zero,zero,zero});
                it->second.at(powers[k][0])=static_cast<int>(k);
            }
            powers.clear();
            for(auto& [tail, indices]: groups) {
                current.indices.push_back(indices);
                powers.push_back(tail);
            }
            levels[i+1].values.resize(groups.size());
        }
    }
    Count zeros(int i, bool projective) {
        auto& [groups, values]=levels[i];
        if (i+1==n) {
            auto ids=groups.at(0);
            int c=values[ids[0]], b=values[ids[1]], a=values[ids[2]];
            if (projective)
                return (c==0) + (field.add[field.add[a][b]][c]==0)*(field.q-1);
            return field.roots[a][b][c];
        }
        Count result=0;
        for(int x=0;x<(projective ? 2 : field.q);++x) {
            auto& dest=levels[i+1].values;
            for(std::size_t k=0;k<groups.size();++k) {
                auto [c,b,a]=groups[k];
                dest[k]=field.add[field.mul[field.add[field.mul[values[a]][x]][values[b]]][x]][values[c]];
            }
            bool normalize=projective && x==1;
            result+=zeros(i+1,projective && !normalize)*(normalize?field.q-1:1);
        }
        return result;
    }
};

std::string decimal(Count value) {
    if (value<10) return std::string(1,char('0'+value));
    return decimal(value/10)+char('0'+value%10);
}

int main() {
    int q,n,t;
    while(std::cin>>q>>n>>t) {
        Field field(q);
        std::map<Powers,int> terms;
        int degree=-1;
        for(int k=0;k<t;++k) {
            long long c; std::cin>>c;
            Powers exp(n); int weight=0;
            for(int& e:exp) {std::cin>>e; weight+=e;}
            if (degree<0) degree=weight;
            if (degree!=weight) throw std::invalid_argument("expected a homogeneous polynomial");
            terms[exp]=(terms[exp]+c%field.p+field.p)%field.p;
        }
        std::vector<Powers> powers;
        std::vector<Byte> coeffs;
        for(auto& [e,c]:terms) if(c) {powers.push_back(e); coeffs.push_back(c);}
        Count total=1;
        for(int j=0;j<n;++j) total*=q;
        Count answer;
        if(powers.empty()) answer=total;
        else if(degree==0) answer=0;
        else answer=Counter(q,n,std::move(powers),std::move(coeffs)).zeros(0,true);
        std::cout<<decimal(answer)<<'\n';
    }
}
