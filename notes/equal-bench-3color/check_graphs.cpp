// Independent implementation of the posted ordered width-two rule semantics.
// g++ -std=c++17 -O3 check_graphs.cpp -o check_graphs
// ./check_graphs candidate.rules N [--first | MASK]       (1 <= N <= 8)
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;

enum Op { Edge, Equal, Less, And, Or, Exists, Not, Prev };

struct Rule { Op op; int a; int b; };

std::vector<Rule> parse(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot read rules");
    const std::array<std::string, 8> names = {"E", "eq", "lt", "and", "or", "ex", "not", "prev"};
    std::vector<Rule> rules;
    std::string op; int a, b;
    while (in >> op >> a >> b) {
        auto it = std::find(names.begin(), names.end(), op);
        if (it == names.end()) throw std::runtime_error("unknown op");
        Op o = static_cast<Op>(it - names.begin());
        int j = static_cast<int>(rules.size());
        auto var = [](int x) { return 1 <= x && x <= 2; };
        auto back = [j](int x) { return 1 <= x && x <= j; };
        if ((o <= Less && !(var(a) && var(b))) || ((o == And || o == Or) && !(back(a) && back(b))) || (o == Exists && !(var(a) && back(b))) || (o == Not && !back(a))) throw std::runtime_error("not well-formed");
        rules.push_back({o, a, b});
    }
    if (rules.empty() || rules.size() > 255) throw std::runtime_error("unsupported rule count");
    for (auto r: rules) if (r.op == Prev && (r.a < 1 || r.a > int(rules.size()))) throw std::runtime_error("bad prev");
    return rules;
}

struct Model {
    int n;
    U full, low, diagonal = 0, lt = 0, gt = 0;
    std::vector<Rule> rules;
    std::vector<int> deps;
    std::array<U, 8> rows{}, columns{};
    std::array<U, 28> edgeBits{};

    Model(int n_, std::vector<Rule> rules_): n(n_), rules(std::move(rules_)) {
        if (n < 1 || n > 8) throw std::runtime_error("supports orders one through eight");
        full = n == 8 ? ~U(0) : (U(1) << (n*n)) - 1;
        low = (U(1) << n) - 1;
        for (int y=0; y<n; ++y) for (int x=0; x<n; ++x) {
            U bit = U(1) << (x+n*y);
            rows[y] |= bit; columns[x] |= bit;
            if (x == y) diagonal |= bit; else {
                (x < y ? lt : gt) |= bit;
                int v=std::max(x,y), u=std::min(x,y);
                edgeBits[v*(v-1)/2+u] |= bit;
            }
        }
        for (auto r: rules) if (r.op == Prev && std::find(deps.begin(),deps.end(),r.a)==deps.end()) deps.push_back(r.a);
    }

    U adjacency(U m) const {
        U v=0;
        while (m) { int b=__builtin_ctzll(m); v |= edgeBits[b]; m &= m-1; }
        return v;
    }

    U existential(int axis, U v) const {
        if (axis == 2) {
            U bits=0;
            for (int y=0;y<n;++y) bits |= v >> (n*y);
            return (bits & low) * columns[0];
        }
        U out=0;
        for (int y=0;y<n;++y) if ((v & rows[y])!=0) out |= rows[y];
        return out;
    }

    std::pair<bool,int> run(U m) const {
        U ed = adjacency(m);
        std::array<U,256> prev{}, cur{};
        const int rounds = n*n*int(rules.size());
        int t=0;
        for (; t<rounds; ++t) {
            int i=1;
            for (auto r: rules) {
                U a;
                switch (r.op) {
                case Edge: a = r.a==r.b ? 0 : ed; break;
                case Equal: a = r.a==r.b ? full : diagonal; break;
                case Less: a = r.a==r.b ? 0 : r.a==1 ? lt : gt; break;
                case And: a = cur[r.a]&cur[r.b]; break;
                case Or: a = cur[r.a]|cur[r.b]; break;
                case Exists: a = existential(r.a,cur[r.b]); break;
                case Not: a = full ^ cur[r.a]; break;
                case Prev: a = prev[r.a]; break;
                default: throw std::runtime_error("op");
                }
                cur[i++] = a;
            }
            bool fixed=true;
            for (int j:deps) { fixed &= prev[j]==cur[j]; prev[j]=cur[j]; }
            // Only these slots are read across rounds. Equality implies that every
            // subsequent round has the same entire result as this round.
            if (fixed) break;
        }
        return {cur[rules.size()]==full, std::min(t+1,rounds)};
    }

    bool color(U m, std::array<int,8>& colors, int v=0) const {
        if (v==n) return true;
        unsigned forbidden=0;
        for (int u=0;u<v;++u) if ((m >> (v*(v-1)/2+u)) & 1) forbidden |= 1u<<colors[u];
        for (int c=0;c<3;++c) if ((forbidden & (1u<<c))==0) {
            colors[v]=c; if (color(m,colors,v+1)) return true;
        }
        return false;
    }
};

int main(int argc,char** argv) {
    if (argc<3 || argc>4) return 2;
    int n=std::stoi(argv[2]);
    Model model(n,parse(argv[1]));
    bool first = argc==4 && std::string(argv[3])=="--first";
    bool one = argc==4 && !first;
    U lim=U(1) << (n*(n-1)/2), start=one ? std::stoull(argv[3]) : 0;
    if(start>=lim) return 2;
    U end=one ? start+1 : lim, checked=0, fp=0, fn=0, yes=0;
    int maxrounds=0; auto t0=std::chrono::steady_clock::now();
    for (U m=start;m<end;++m) {
        auto [out,rounds] = model.run(m); maxrounds=std::max(maxrounds,rounds);
        std::array<int,8> cols{}; bool ref=model.color(m,cols);
        ++checked; yes+=ref; fp+=out&&!ref; fn+=!out&&ref;
        if (one || (out!=ref && fp+fn<=3)) {
            std::cout<<"n="<<n<<" mask="<<m<<" answer="<<out<<" threeColorable="<<ref<<" evaluatedRounds="<<rounds;
            if(ref) { std::cout<<" coloring="; for(int i=0;i<n;++i) std::cout<<cols[i]; }
            std::cout<<'\n';
        }
        if(first && out!=ref) break;
    }
    auto dt=std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    std::cout<<"order="<<n<<" checked="<<checked<<" totalGraphs="<<lim<<" colorable="<<yes<<" falsePositive="<<fp<<" falseNegative="<<fn<<" maxEvaluatedRounds="<<maxrounds<<" seconds="<<dt<<'\n';
}
