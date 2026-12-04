import PendantClass
import ConvergenceMeasure

namespace EqualBench.VertexRound

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio

/-- The hub mask: vertex `0` alone. -/
def hub (n : Nat) : USet n := fun v => decide (v.val = 0)

/-- Membership in the hub is exactly the value `0`. -/
theorem hub_yes {n : Nat} (v : Fin n) : hub n v = true ↔ v.val = 0 := by
  simp [hub]

/-- In the pendant family, vertex `0` is adjacent to every other vertex. -/
theorem hub_adjacent {n : Nat} (hn : 4 ≤ n) {v : Fin n} (h : v.val ≠ 0) :
    adj (pendantMask n) 0 v.val = true := by
  apply (pendant_adj (by omega) v.isLt).mpr
  refine ⟨Ne.symm h, ?_⟩
  by_cases small : v.val < 4
  · exact Or.inl ⟨by decide, small⟩
  · exact Or.inr (Or.inl ⟨rfl, by omega⟩)

/-- The hub is an independent set. -/
theorem hub_independent {n : Nat} (a : USet n) (hubA : ∀ v, a v = true ↔ v.val = 0) :
    Independent (pendantMask n) a := by
  intro u v au av
  have hu : u.val = 0 := (hubA u).mp au
  have hv : v.val = 0 := (hubA v).mp av
  have eq : u = v := Fin.ext (hu.trans hv.symm)
  simp [eq, adj]

/-- The greedy first class cannot grow past the hub: its available set is empty. -/
theorem hub_available_empty {n : Nat} (hn : 4 ≤ n) (a : USet n)
    (hubA : ∀ v, a v = true ↔ v.val = 0) :
    available (pendantMask n) a = empty := by
  funext v
  apply false_of_no
  intro yes
  obtain ⟨notA, noNeighbor⟩ := no_room.mp yes
  let z : Fin n := ⟨0, by omega⟩
  have az : a z = true := (hubA z).mpr rfl
  have noAdj := noNeighbor z az
  by_cases h : v.val = 0
  · rw [(hubA v).mpr h] at notA
    exact Bool.noConfusion notA
  · have adjYes : adj (pendantMask n) v.val 0 = true := by
      rw [adj_comm (pendantMask n) v.val 0]
      exact hub_adjacent hn h
    rw [adjYes] at noAdj
    exact Bool.noConfusion noAdj

/-- A retry from the saved hub keeps only the seed: the base contributes nothing. -/
theorem hub_repair_single {n : Nat} (hn : 4 ≤ n) (a s : USet n)
    (hubA : ∀ v, a v = true ↔ v.val = 0) (outside : ∀ v, s v = true → v.val ≠ 0)
    (some : someVertex s = true) :
    repairStart (pendantMask n) a s = s := by
  have baseEmpty : both a (without (neighbors (pendantMask n) s)) = empty := by
    funext x
    apply false_of_no
    intro yes
    obtain ⟨ax, notNeighbor⟩ := both_yes.mp yes
    have x0 : x.val = 0 := (hubA x).mp ax
    have noN : neighbors (pendantMask n) s x = false := by
      simpa [without] using notNeighbor
    obtain ⟨y, sy⟩ := someVertex_true.mp some
    have edge : adj (pendantMask n) x.val y.val = true := by
      rw [x0]
      exact hub_adjacent hn (outside y sy)
    have yesN : neighbors (pendantMask n) s x = true :=
      someVertex_true.mpr ⟨y, by simp [edge, sy]⟩
    rw [yesN] at noN
    exact Bool.noConfusion noN
  unfold repairStart
  rw [baseEmpty]
  rfl

/-- The same, phrased for the trial loop whose seeds are least elements. -/
theorem hub_repair_least {n : Nat} (hn : 4 ≤ n) (a p : USet n)
    (hubA : ∀ v, a v = true ↔ v.val = 0) (outside : ∀ v, p v = true → v.val ≠ 0)
    (some : someVertex (least p) = true) :
    repairStart (pendantMask n) a (least p) = least p :=
  hub_repair_single hn a (least p) hubA
    (fun v hv => outside v (least_yes.mp hv).1) some

/-- The greedy step from the empty set is the hub, for any `n` with a vertex. -/
theorem least_full_eq_hub {n : Nat} (pos : 0 < n) :
    least (n := n) (fun _ => true) = hub n := by
  funext v
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [least_yes] at h
    rw [hub_yes]
    by_contra hne
    exact Bool.noConfusion (h.2 ⟨0, pos⟩ (Nat.pos_of_ne_zero hne))
  · intro h
    rw [hub_yes] at h
    rw [least_yes]
    exact ⟨rfl, fun u hu => (Nat.not_lt_zero u.val (h ▸ hu)).elim⟩

/-- From the empty first class the greedy step keeps exactly the hub. -/
theorem pendant_initial_first {n : Nat} (hn : 4 ≤ n) :
    least (available (pendantMask n) (empty : USet n)) = hub n := by
  rw [available_empty]
  exact least_full_eq_hub (by omega)

end EqualBench.VertexRound
