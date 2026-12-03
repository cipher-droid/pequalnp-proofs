// Local census of the published 120-rule template under several vertex orders.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Bits = __uint128_t;
using Graph = std::uint64_t;

struct Rule {
    enum Op { edge, eq, lt, and_, or_, ex, not_, prev } op;
    int i, j;
};

std::vector<Rule> parse_rules(const char* path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open rule list");
    const std::array<std::string, 8> names{"E", "eq", "lt", "and", "or", "ex", "not", "prev"};
    std::vector<Rule> out;
    std::string op;
    while (in >> op) {
        int i, j;
        if (!(in >> i >> j)) throw std::runtime_error("incomplete rule");
        auto it = std::find(names.begin(), names.end(), op);
        if (it == names.end()) throw std::runtime_error("unknown rule");
        auto code = static_cast<Rule::Op>(it - names.begin());
        auto endpoint = [](int v) { return v >= 1 && v <= 2; };
        auto earlier = [&](int v) { return v >= 1 && v <= static_cast<int>(out.size()); };
        bool ok = code <= Rule::lt ? endpoint(i) && endpoint(j) :
            code <= Rule::or_ ? earlier(i) && earlier(j) :
            code == Rule::ex ? endpoint(i) && earlier(j) :
            code == Rule::not_ ? earlier(i) : i >= 1 && i <= 120;
        if (!ok) throw std::runtime_error("ill-formed rule");
        out.push_back({code, i, j});
    }
    if (out.size() != 120) throw std::runtime_error("expected 120 rules");
    return out;
}

constexpr int edge_index(int a, int b) {
    if (a > b) std::swap(a, b);
    return b * (b - 1) / 2 + a;
}

constexpr bool edge(Graph m, int a, int b) {
    return a != b && (m >> edge_index(a, b) & 1);
}

template<int N>
class Model {
    static_assert(N == 9 || N == 10 || N == 11);
    static constexpr Bits full = (Bits(1) << (N*N)) - 1;
    static constexpr Bits row = (Bits(1) << N) - 1;
    static constexpr Bits col = [] { Bits x=0; for (int y=0;y<N;++y) x |= Bits(1) << (N*y); return x; }();
    Bits lt = 0, gt = 0, eq = 0;
    std::array<Bits, N*(N-1)/2> links{};
    std::vector<Rule> rules;
    std::vector<int> reads_prev;

    // Exact OR of the N shifts, with no bleed from the next row into a row's first bit.
    template<int step>
    static Bits compress(Bits x) {
        Bits two = x | (x >> step);
        Bits four = two | (two >> (2*step));
        Bits eight = four | (four >> (4*step));
        if constexpr (N == 9) return eight | (x >> (8*step));
        else if constexpr (N == 10) return eight | (two >> (8*step));
        else return eight | ((two | (x >> (2*step))) >> (8*step));
    }

    static Bits exists(int variable, Bits x) {
        return variable == 1 ? (compress<1>(x) & col) * row : (compress<N>(x) & row) * col;
    }

    bool color_go(Graph m, std::array<int,N>& cs, int v, int used) const {
        if (v == N) return true;
        unsigned banned = 0;
        for (int u = 0; u < v; ++u) if (edge(m,u,v)) banned |= 1u << cs[u];
        for (int c = 0; c <= used && c < 3; ++c) if (!(banned >> c & 1)) {
            cs[v] = c;
            if (color_go(m,cs,v+1,std::max(used,c+1))) return true;
        }
        return false;
    }

public:
    explicit Model(std::vector<Rule> r): rules(std::move(r)) {
        for (int y=0;y<N;++y) for(int x=0;x<N;++x) {
            const Bits b = Bits(1) << (x+N*y);
            if (x==y) eq |= b;
            else {
                (x<y ? lt : gt) |= b;
                links[edge_index(x,y)] |= b;
            }
        }
        for (auto r:rules) if(r.op==Rule::prev && std::find(reads_prev.begin(),reads_prev.end(),r.i)==reads_prev.end())
            reads_prev.push_back(r.i);
    }

    bool color(Graph m) const {
        std::array<int,N> cols{};
        return color_go(m,cols,0,0);
    }

    bool answer(Graph m, bool stop_at_fixed = true) const {
        Bits E=0;
        while(m) { E |= links[__builtin_ctzll(m)]; m &= m-1; }
        std::array<Bits,121> previous{}, now;
        for(int t=0;t<120*N*N;++t) {
            int k=1;
            for(auto [op,i,j]:rules) {
                Bits a=0;
                switch(op) {
                case Rule::edge: a = i==j ? 0 : E; break;
                case Rule::eq:   a = i==j ? full : eq; break;
                case Rule::lt:   a = i==j ? 0 : i==1 ? lt : gt; break;
                case Rule::and_: a = now[i] & now[j]; break;
                case Rule::or_:  a = now[i] | now[j]; break;
                case Rule::ex:   a = exists(i, now[j]); break;
                case Rule::not_: a = now[i] ^ full; break;
                case Rule::prev: a = previous[i]; break;
                }
                now[k++]=a;
            }
            bool stable=true;
            for(int i: reads_prev) { stable &= previous[i]==now[i]; previous[i]=now[i]; }
            if (stable && stop_at_fixed) break;
        }
        return now[120]==full;
    }
};

template<int N>
Graph decode(std::string s) {
    if (!s.empty() && s.back()=='\r') s.pop_back();
    constexpr int nbits = N*(N-1)/2;
    if (s.size()!=1+(nbits+5)/6 || s[0]!=char(63+N)) throw std::runtime_error("bad graph6 order or length");
    Graph m=0;
    int k=0;
    for(std::size_t i=1;i<s.size();++i) {
        int c=s[i]-63;
        if(c<0 || c>63) throw std::runtime_error("bad graph6 digit");
        for (int b=5;b>=0;--b,++k) {
            bool bit=(c>>b)&1;
            if (k<nbits) m |= Graph(bit)<<k;
            else if(bit) throw std::runtime_error("nonzero graph6 padding");
        }
    }
    return m;
}

template<std::size_t N>
Graph relabel(Graph m,const std::array<int,N>& order) {
    Graph out=0;
    for (int j=1;j<static_cast<int>(N);++j) for(int i=0;i<j;++i)
        if(edge(m,order[i],order[j])) out|=Graph(1)<<edge_index(i,j);
    return out;
}

template<int N>
std::array<int,N> cycle(int offset, int step) {
    std::array<int,N> p{};
    for(int i=0;i<N;++i) p[i]=(N+offset+step*i)%N;
    return p;
}

template<int N>
std::pair<bool,bool> portfolio(const Model<N>& model, Graph graph, bool base, bool reverse) {
    if (base || reverse) return {true, true};
    for (int k=1;k<N;++k) if (model.answer(relabel(graph,cycle<N>(k,1)))) return {true,true};
    for (int k=0;k<N-1;++k) if (model.answer(relabel(graph,cycle<N>(k,-1)))) return {false,true};
    return {false,false};
}

template<int N>
void census(const Model<N>& model, bool colorable_only, bool list_all_misses) {
    std::string line;
    std::uint64_t n=0, colorable=0, evaluated_noncolorable=0;
    std::array<std::uint64_t,5> fp{}, fn{};
    while(std::getline(std::cin,line)) {
        Graph m=decode<N>(line);
        bool truth=model.color(m);
        ++n; colorable+=truth;
        if (!truth && colorable_only) continue;
        evaluated_noncolorable+=!truth;
        bool base=model.answer(m);
        bool rev=model.answer(relabel(m,cycle<N>(N-1,-1)));
        auto [plus_cycles, dihedral]=portfolio(model,m,base,rev);
        std::array<bool,5> pred{base,rev,base||rev,plus_cycles,dihedral};
        for(std::size_t i=0;i<pred.size();++i) { fp[i]+=pred[i]&&!truth; fn[i]+=!pred[i]&&truth; }
        if (truth && !dihedral) std::cout<<"miss "<<line<<" "<<m<<'\n';
        if (truth && !(base||rev) && fn[2]<=12) std::cout<<"miss_both "<<line<<" "<<m<<'\n';
        if (truth && !base && (list_all_misses || fn[0]<=12)) std::cout<<"miss_identity "<<line<<" "<<m<<'\n';
        if (n<=4 && base!=model.answer(m,false)) throw std::runtime_error("early exit disagrees with full clock");
    }
    std::cout<<"n="<<N<<" graphs="<<n<<" colorable="<<colorable<<" tested_noncolorable="<<evaluated_noncolorable<<'\n';
    const std::array<std::string,5> names{"identity","reverse","identity_reverse","reverse_plus_cycles","dihedral"};
    for(std::size_t i=0;i<names.size();++i) {
        std::cout<<"policy="<<names[i]<<" false_negative="<<fn[i]<<" false_positive=";
        if(colorable_only) std::cout<<"not_censused\n";
        else std::cout<<fp[i]<<'\n';
    }
    if(n==0 || std::any_of(fp.begin(),fp.end(),[](auto x){return x!=0;})) throw std::runtime_error("empty census or a false positive");
}

template<int N>
void orbit(const Model<N>& model, Graph m, bool stop_on_yes) {
    std::unordered_map<Graph,bool> cache;
    auto go=[&](Graph g){
        auto seen=cache.find(g);
        if(seen!=cache.end()) return seen->second;
        return cache.emplace(g,model.answer(g)).first->second;
    };
    std::array<int,N> p{};
    std::iota(p.begin(),p.end(),0);
    std::uint64_t labels=0, yes=0, by_rev=0, by_dih=0;
    Graph witness=0, first_both_fail=0, first_dihedral_fail=0;
    do {
        Graph g=relabel(m,p);
        bool a=go(g);
        if(a && yes==0) witness=g;
        ++labels; yes+=a;
        if(stop_on_yes) { if(a) break; else continue; }
        bool rev=a || go(relabel(g,cycle<N>(N-1,-1)));
        bool dih=rev;
        for(int s=0;s<N && !dih;++s)
            dih=go(relabel(g,cycle<N>(s,1))) || go(relabel(g,cycle<N>(s,-1)));
        if (!rev && first_both_fail==0) first_both_fail=g;
        if (!dih && first_dihedral_fail==0) first_dihedral_fail=g;
        by_rev+=rev; by_dih+=dih;
    } while(std::next_permutation(p.begin(),p.end()));
    std::cout<<"mask="<<m<<" permutations="<<labels<<" distinct_masks="<<cache.size()<<" accepted="<<yes<<" first_accept="<<witness;
    if(!stop_on_yes) std::cout<<" identity_reverse="<<by_rev<<" dihedral="<<by_dih<<" first_both_fail="<<first_both_fail<<" first_dihedral_fail="<<first_dihedral_fail;
    std::cout<<'\n';
}

std::uint64_t next_random(std::uint64_t& state) {
    // Fixed seed and SplitMix64 keep the planted corpus reproducible without a library RNG.
    std::uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

template<int N>
void plant(const Model<N>& model, std::uint64_t count) {
    if (count==0 || count>2000000) throw std::runtime_error("planted sample must be 1..2000000");
    std::uint64_t state = 7726;
    std::uint64_t identity_fail=0, reverse_fail=0, both_fail=0, dihedral_fail=0;
    for(std::uint64_t t=0;t<count;++t) {
        std::array<int,N> color{};
        for(int i=0;i<N;++i) color[i]=t%2==0 ? i%3 : int(next_random(state)%3);
        for(int i=N-1;i>0;--i) std::swap(color[i],color[next_random(state)%(i+1)]);
        const std::uint64_t density=35+next_random(state)%61;
        Graph m=0;
        for(int j=1;j<N;++j) for(int i=0;i<j;++i)
            if(color[i]!=color[j] && next_random(state)%100<density) m |= Graph(1)<<edge_index(i,j);
        if (t<100 && !model.color(m)) throw std::runtime_error("planted coloring failed");
        bool a=model.answer(m);
        bool b=model.answer(relabel(m,cycle<N>(N-1,-1)));
        identity_fail+=!a; reverse_fail+=!b; both_fail+=!(a||b);
        if (!(a||b)) {
            auto [_, d]=portfolio(model,m,a,b);
            dihedral_fail+=!d;
            if(both_fail<=4 || (!d && dihedral_fail<=4)) {
                std::cout<<"pair_fail mask="<<m<<" reverse="<<relabel(m,cycle<N>(N-1,-1))<<" dihedral_accept="<<d<<" coloring=";
                for(int c:color) std::cout<<c;
                std::cout<<'\n';
            }
        }
    }
    std::cout<<"n="<<N<<" seed=7726 samples="<<count<<" identity_fail="<<identity_fail<<" reverse_fail="<<reverse_fail
             <<" both_fail="<<both_fail<<" dihedral_fail="<<dihedral_fail<<'\n';
}

template<int N>
void run(const std::vector<Rule>& rules, std::string mode, std::uint64_t m) {
    const Model<N> model(rules);
    if(m >= (Graph(1)<<(N*(N-1)/2))) throw std::runtime_error("mask out of range");
    if(mode=="census" || mode=="census-colorable" || mode=="list-misses")
        census(model,mode!="census",mode=="list-misses");
    else if(mode=="orbit" || mode=="find") orbit(model,m,mode=="find");
    else if(mode=="one") std::cout<<"mask="<<m<<" answer="<<model.answer(m)<<" colorable="<<model.color(m)<<'\n';
    else if(mode=="plant") plant(model,m);
    else throw std::runtime_error("usage: orbitbench RULES 9|10|11 census | census-colorable | list-misses | orbit MASK | find MASK | one MASK | plant COUNT");
}

int main(int argc,char** argv) {
    if(argc!=4 && argc!=5) return 2;
    try {
        const std::string mode=argv[3];
        const bool reads_stdin=mode=="census" || mode=="census-colorable" || mode=="list-misses";
        if (reads_stdin != (argc==4)) throw std::runtime_error("expected one mask for this mode");
        const auto rules=parse_rules(argv[1]);
        int n=std::stoi(argv[2]);
        auto m=argc==5 ? std::stoull(argv[4]) : 0;
        if(n==9) run<9>(rules,mode,m);
        else if(n==10) run<10>(rules,mode,m);
        else if(n==11) run<11>(rules,mode,m);
        else throw std::runtime_error("supports n=9, n=10, or n=11");
    } catch(const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
    return 0;
}
