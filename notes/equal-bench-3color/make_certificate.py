"""Print a Lean certificate. The proposed trace is untrusted until Lean checks it."""
import argparse
from witness import RULES, coloring, induced, simulate


ORDER = 9
REJECT = 58046486794
RELABEL = (0, 1, 2, 3, 4, 6, 5, 7, 8)


def nat(x):
    return str(x) if len(str(x)) <= 20 else f'({x >> 40} * 2^40 + {x % (1 << 40)})'


def rules_string():
    return ', '.join(f'.{op} {a}' + (f' {b}' if op not in {'not', 'prev'} else '') for op, a, b in RULES)


def certificate(swap=False):
    n = ORDER
    m = induced(REJECT, RELABEL) if swap else REJECT
    states = []
    out, (end, period) = simulate(n, m, states)
    assert out == swap and period == 1 and states[end] == states[end + 1]
    assert len(states[0]) == 1 + len(RULES) and not any(states[0])
    coloring_vec = coloring(n, m)
    assert coloring_vec is not None
    colors = sum(c * 3**i for i, c in enumerate(coloring_vec))
    full_clock = len(RULES) * n**2
    vals = sorted({x for st in states for x in st[1:]})
    names = {x: f'm{i}' for i, x in enumerate(vals)}
    ns = 'EqualBench.NineSwap' if swap else 'EqualBench.NineVertex'
    lines = ['import NineVertex' if swap else 'import PEqualNP.Defs.UniformTemplate', '', f'namespace {ns}', 'open PEqualNP.UniformTemplate']
    if swap:
        lines += ['open EqualBench.NineVertex', '']
    else:
        lines += ['', f'def rules : List Rule := [{rules_string()}]', '']
    lines += [f'private def {names[x]} : Nat := {nat(x)}' for x in vals]
    for i, st in enumerate(states[:end + 1]):
        lines += ['', f'private def s{i} : List Nat := [' + ', '.join(names[x] for x in st[1:]) + ']']
    for i in range(end + 1):
        lines += ['', 'set_option maxHeartbeats 8000000 in', f'private theorem step{i} : round {n} 2 {m} rules s{i} = s{min(end, i + 1)} := by decide +kernel']
    lines += ['', 'private theorem advance {n r m k : Nat} {rs : List Rule} {s t : List Nat}',
              '    (h : round n r m rs s = t) : iter n r m rs (k + 1) s = iter n r m rs k t := by', '  rw [iter, h]', '',
              'private theorem fixed {n r m : Nat} {rs : List Rule} {s : List Nat}',
              '    (h : round n r m rs s = s) (k : Nat) : iter n r m rs k s = s := by', '  induction k with',
              '  | zero => rfl', '  | succ k ih => rw [iter, h, ih]', '',
              f'private theorem stopped : iter {n} 2 {m} rules {full_clock} s0 = s{end} := by', '  calc']
    for i in range(end):
        lhs = f'iter {n} 2 {m} rules {full_clock} s0' if i == 0 else '_'
        lines += [f'    {lhs} = iter {n} 2 {m} rules {full_clock-i-1} s{i+1} := advance step{i}']
    lines += [f'    _ = s{end} := fixed step{end} _', '',
              'private theorem answer_from_trace {n r m d k : Nat} {rs : List Rule} {init final : List Nat} {b : Bool}',
              '    (hd : rs.length = d) (hk : d * n ^ r = k)',
              '    (hi : (rs.map fun _ => 0) = init) (hs : iter n r m rs k init = final)',
              '    (ho : (getRel final d == 2 ^ (n ^ r) - 1) = b) : answer n r m rs = b := by',
              '  unfold answer', '  simp only [hd, hk, hi, hs]', '  exact ho']
    bool_lit = 'true' if out else 'false'
    name = 'acceptance' if swap else 'rejection'
    lines += ['', 'private theorem wellformed : WellFormed 2 true rules = true := by decide +kernel', '',
              f'private theorem output_at_stop : (getRel s{end} {len(RULES)} == 2 ^ ({n} ^ 2) - 1) = {bool_lit} := by decide +kernel', '',
              f'private theorem clock_ok : {len(RULES)} * {n} ^ 2 = {full_clock} := rfl', '',
              f'private theorem length_ok : rules.length = {len(RULES)} := rfl', '',
              'private theorem init_ok : (rules.map fun _ => (0 : Nat)) = s0 := rfl', '',
              f'private theorem colors_ok : threeCol {n} {m} = true := by', '  unfold threeCol', '  apply List.any_eq_true.mpr',
              f'  exact ⟨{colors}, List.mem_range.mpr (by decide +kernel), by decide +kernel⟩', '',
              f'theorem {name} : WellFormed 2 true rules = true ∧ answer {n} 2 {m} rules = {bool_lit} ∧ threeCol {n} {m} = true :=',
              '  ⟨wellformed, answer_from_trace length_ok clock_ok init_ok stopped output_at_stop, colors_ok⟩']
    if swap:
        lines += ['', 'def swap56 (v : Fin 9) : Fin 9 := if v = 5 then 6 else if v = 6 then 5 else v', '',
                  'theorem order_sensitive :', '    (∀ v : Fin 9, swap56 (swap56 v) = v) ∧',
                  f'    (∀ u v : Fin 9, adj {m} u.val v.val = adj {REJECT} (swap56 u).val (swap56 v).val) ∧',
                  f'    threeCol 9 {REJECT} = true ∧ threeCol 9 {m} = true ∧',
                  f'    answer 9 2 {REJECT} rules = false ∧ answer 9 2 {m} rules = true := by',
                  '  exact ⟨by decide +kernel, by decide +kernel, rejection.2.2, acceptance.2.2, rejection.2.1, acceptance.2.1⟩']
    lines += ['', f'end {ns}', '']
    return '\n'.join(lines)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('reject', 'swap'))
    print(certificate(parser.parse_args().mode == 'swap'), end='')
