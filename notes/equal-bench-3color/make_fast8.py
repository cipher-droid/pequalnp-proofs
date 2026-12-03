"""Specialize the independently implemented rules to eight vertices (64 tuples)."""
from pathlib import Path


ROOT = Path(__file__).resolve().parent
rules = [line.split() for line in (ROOT/'candidate.rules').read_text().splitlines()]
prev = sorted({int(a) for op, a, _ in rules if op == 'prev'})


def render():
    p = ['#define main reference_main', '#include "check_graphs.cpp"', '#undef main', '''
inline U ex1(U u) { u |= u >> 4; u |= u >> 2; u |= u >> 1; return (u & 0x0101010101010101ULL)*255; }
inline U ex2(U u) { u |= u >> 32; u |= u >> 16; u |= u >> 8; return (u & 255)*0x0101010101010101ULL; }
bool fast(const Model& model, U m) {
const U graph = model.adjacency(m), eq = model.diagonal, gt = model.gt;
''', 'U '+', '.join(f'p{j}=0' for j in prev)+';', f'for(int t=0;t<{len(rules)*64};++t) {{']
    for i, (op,a,b) in enumerate(rules, 1):
        a, b = int(a), int(b)
        if op == 'prev': expr = f'p{a}'
        elif op == 'eq': assert (a,b) == (1,2); expr='eq'
        elif op == 'lt': assert (a,b) == (2,1); expr='gt'
        elif op == 'E': assert (a,b) == (1,2); expr='graph'
        elif op == 'not': expr=f'~v{a}'
        elif op == 'and': expr=f'v{a} & v{b}'
        elif op == 'or': expr=f'v{a} | v{b}'
        elif op == 'ex': expr=f'ex{a}(v{b})'
        else: raise AssertionError(op)
        p.append(f'const U v{i}={expr};')
    p.append('if ('+' && '.join(f'v{j}==p{j}' for j in prev)+f') return v{len(rules)}==~U(0);')
    p.append('\n'.join(f'p{j}=v{j};' for j in prev))
    p.append('} return p120==~U(0); }')
    p.append('''
int main(int argc,char** argv){
 if(argc!=5) return 2;
 Model model(8,parse(argv[1])); U start=std::stoull(argv[2]), end=std::stoull(argv[3]);
 if (end>(U(1)<<28) || end<start) return 2;
 bool first=std::string(argv[4])=="first"; U yes=0,fp=0,fn=0,count=0;
 for(U j=start;j<end;++j) {
   // A bijection modulo 2^28 since the multiplier is odd: no duplicate or omitted graph.
   U m=(j*73856093ULL+19349663ULL)&((U(1)<<28)-1);
   auto answer=fast(model,m); std::array<int,8> c{}; bool ref=model.color(m,c);
   if ((j-start)<400 || ((j & 65535)==0) || answer!=ref) {
     if(model.run(m).first!=answer) throw std::runtime_error("fast path differs from rule interpreter");
   }
   ++count; yes+=ref; fp+=answer&&!ref; fn+=!answer&&ref;
   if(answer!=ref && fp+fn<=3) {
     std::cout<<"witness j="<<j<<" mask="<<m<<" answer="<<answer<<" threeColorable="<<ref<<" coloring=";
     if(ref) for(auto v:c) std::cout<<v; std::cout<<std::endl;
     if(first) break;
   }
 }
 std::cout<<"start="<<start<<" end="<<end<<" checked="<<count<<" colorable="<<yes<<" falsePositive="<<fp<<" falseNegative="<<fn<<std::endl;
}
''')
    return '\n'.join(p)


if __name__=='__main__':
    print(render())
