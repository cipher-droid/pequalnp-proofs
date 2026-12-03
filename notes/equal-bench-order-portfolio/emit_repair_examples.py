"""Generate Lean finite fixed-point certificates from the literal rule evaluator."""

from circulants import circulate
from greedy_repair import bfs_order, block_family, edge_mask, neighbors
from witness import RULES, simulate


SLOTS = (79, 83, 86, 93, 96, 99, 120)


def emit_case(name: str, n: int, mask: int, expect: bool) -> None:
    """Print a proof using small projected checkpoints and a symbolic clock."""
    states: list[tuple[int, ...]] = []
    answer, (prefix, period) = simulate(n, mask, states)
    assert answer is expect and period == 1
    checkpoints = [*range(0, prefix, 8), prefix]
    for t in checkpoints:
        values = ", ".join(hex(states[t][slot]) for slot in SLOTS)
        print(f"private def {name}s{t} : ReplayState := ({values})\n")
    for a, b in zip(checkpoints, checkpoints[1:]):
        print(f"private theorem {name}h{a} : replay {n} {mask} {b-a} {name}s{a} = {name}s{b} := by decide +kernel\n")
    print(f"private theorem {name}fixed : replay {n} {mask} 1 {name}s{prefix} = {name}s{prefix} := by decide +kernel\n")
    print(f"private theorem {name}prefix : replay {n} {mask} {prefix} {name}s0 = {name}s{prefix} := by")
    print("  calc")
    for a, b in zip(checkpoints, checkpoints[1:]):
        print(f"    {'replay '+str(n)+' '+str(mask)+' '+str(prefix)+' '+name+'s0' if not a else '_'} ="
              f" replay {n} {mask} {prefix-b} {name}s{b} := replay_advance (a := {b-a}) (b := {prefix-b}) {name}h{a}")
    print(f"    _ = {name}s{prefix} := rfl\n")
    out = str(expect).lower()
    print(f"private theorem {name}out : (replayOutput {n} {mask} {name}s{prefix} == 2 ^ ({n} ^ 2) - 1) = {out} := by decide +kernel\n")
    print(f"private theorem {name}answer : answer {n} 2 {mask} candidate = {out} :=")
    print(f"  replay_after_fixed (elapsed := {len(RULES)*n*n-1}) (by decide) rfl (by decide)"
          f" {name}prefix {name}fixed {name}out\n")


def main() -> None:
    g, coloring = block_family(2)
    initial = edge_mask(g, list(range(len(g))))
    grouped_order = sorted(range(len(g)), key=coloring.__getitem__)
    grouped = edge_mask(g, grouped_order)
    color_code = sum(c * 3**i for i, c in enumerate(coloring))
    old18 = circulate(18, (4, 7))
    g18 = neighbors(18, old18)
    order18 = bfs_order(g18, 0, False)
    new18 = edge_mask(g18, order18)

    print("""import PortfolioWitness
import RepairFamily

namespace EqualBench.GreedyRepair.Examples

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio EqualBench.OrderPortfolio.Witness

private def queueBfs (n mask : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel+1, u :: rest, seen =>
      let fresh := (List.range n).filter (fun v => adj mask u v && !seen.contains v)
      queueBfs n mask fuel (rest ++ fresh) (seen ++ fresh)
""")
    for name, n, mask, expect in (
        ("block", 10, initial, False), ("grouped", 10, grouped, True), ("bfs", 18, new18, True),
        ("triangle", 3, 7, True), ("prism", 6, 29327, True),
    ):
        emit_case(name, n, mask, expect)

    print(f"""private def groupOrder : List Nat := {grouped_order}

private def traversal18 : List Nat := {order18}

private theorem block_colored : threeCol 10 {initial} = true := by
  unfold threeCol
  exact List.any_eq_true.mpr ⟨{color_code}, List.mem_range.mpr (by decide), by decide +kernel⟩

-- The first example uses the same adjacency as the general two-block family.
theorem two_blocks_grouped :
    (∀ u v : Vertex 2, adj {initial} (label u) (label v) = true ↔ edge u v) ∧
    threeCol 10 {initial} = true ∧ answer 10 2 {initial} candidate = false ∧
    groupOrder.Nodup ∧ groupOrder.length = 10 ∧ (∀ i : Fin 10, groupOrder.getD i.val 10 < 10) ∧
    (∀ i j : Fin 10, adj {grouped} i.val j.val = adj {initial} (groupOrder.getD i.val 10) (groupOrder.getD j.val 10)) ∧
    answer 10 2 {grouped} candidate = true := by
  refine ⟨?_, block_colored, blockanswer, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, groupedanswer⟩
  unfold edge label
  decide +kernel

-- The original 18-vertex rejection is checked by OrderPortfolio.Witness.dihedral_witness.
theorem bfs18_recovers :
    queueBfs 18 {old18} 18 [0] [0] = traversal18 ∧
    traversal18.Nodup ∧ traversal18.length = 18 ∧ (∀ i : Fin 18, traversal18.getD i.val 18 < 18) ∧
    (∀ i j : Fin 18, adj {new18} i.val j.val = adj {old18} (traversal18.getD i.val 18) (traversal18.getD j.val 18)) ∧
    answer 18 2 {new18} candidate = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, bfsanswer⟩

theorem triangle_prism_accepted : answer 3 2 7 candidate = true ∧ answer 6 2 29327 candidate = true :=
  ⟨triangleanswer, prismanswer⟩

end EqualBench.GreedyRepair.Examples""")


if __name__ == "__main__":
    main()
