import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

namespace EqualBench.GreedyRepair

abbrev Vertex (n : Nat) := Fin n × Fin 5

private def within (u v : Fin 5) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  decide ((a = 0 ∧ (b = 2 ∨ b = 3)) ∨
    (a = 1 ∧ (b = 3 ∨ b = 4)) ∨ (2 ≤ a ∧ a < b))

def edge {n : Nat} (u v : Vertex n) : Prop :=
  (u.1 = v.1 ∧ within u.2 v.2 = true) ∨
  ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ 2 ≤ u.2.val ∧ u.2 = v.2)

private theorem within_symm (u v : Fin 5) : within u v = within v u := by
  unfold within
  rw [min_comm u.val v.val, max_comm u.val v.val]

theorem edge_symm {n : Nat} {u v : Vertex n} (h : edge u v) : edge v u := by
  rcases h with ⟨same, h⟩ | ⟨step, large, tag⟩
  · exact Or.inl ⟨same.symm, (within_symm v.2 u.2).trans h⟩
  · exact Or.inr ⟨step.symm, by rw [← tag]; exact large, tag.symm⟩

private def localColor (u : Fin 5) : Nat :=
  if u = 0 ∨ u = 4 then 2 else if u = 3 then 1 else 0

private theorem localColor_lt (u : Fin 5) : localColor u < 3 :=
  (by decide : ∀ v : Fin 5, localColor v < 3) u

private theorem localColor_proper (u v : Fin 5) (e : within u v = true) :
    localColor u ≠ localColor v :=
  (by decide : ∀ a b : Fin 5, within a b = true → localColor a ≠ localColor b) u v e

def color {n : Nat} (v : Vertex n) : Nat := (v.1.val + localColor v.2) % 3

theorem color_lt {n : Nat} (v : Vertex n) : color v < 3 := Nat.mod_lt _ (by decide)

theorem color_proper {n : Nat} {u v : Vertex n} (e : edge u v) : color u ≠ color v := by
  intro sameColor
  rcases e with ⟨same, h⟩ | ⟨step, _, tag⟩
  · have hu := localColor_lt u.2
    have hv := localColor_lt v.2
    have hn := localColor_proper u.2 v.2 h
    unfold color at sameColor
    rw [same] at sameColor
    omega
  · unfold color at sameColor
    rw [tag] at sameColor
    rcases step with h | h <;> omega

def base {n : Nat} (v : Vertex n) : Prop := v.2.val < 2

def label {n : Nat} (v : Vertex n) : Nat := 5 * v.1.val + v.2.val

def independent {n : Nat} (s : Set (Vertex n)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ¬ edge u v

def bipartiteRest {n : Nat} (s : Set (Vertex n)) : Prop :=
  ∃ c : Vertex n → Bool, ∀ u v, u ∉ s → v ∉ s → edge u v → c u ≠ c v

def greedy {n : Nat} (s : Set (Vertex n)) : Prop :=
  ∀ v, v ∈ s ↔ ∀ u ∈ s, label u < label v → ¬ edge u v

private theorem lower_neighbor_aux (a b : Fin 5) (ha : b.val < 2)
    (e : within a b = true) : b.val < a.val :=
  (by decide : ∀ u v : Fin 5, v.val < 2 → within u v = true → v.val < u.val) a b ha e

private theorem earlier_neighbor {n : Nat} (v : Vertex n) (hv : ¬ base v) :
    ∃ u : Vertex n, base u ∧ label u < label v ∧ edge u v := by
  obtain ⟨a, hb, hl, he⟩ :=
    (by decide : ∀ b : Fin 5, ¬ b.val < 2 →
      ∃ a : Fin 5, a.val < 2 ∧ a.val < b.val ∧ within a b = true) v.2 hv
  refine ⟨(v.1, a), hb, ?_, Or.inl ⟨rfl, he⟩⟩
  simpa [label] using hl

-- The numerical label order selects precisely the two non-triangle vertices in each block.
theorem greedy_iff_base {n : Nat} (s : Set (Vertex n)) : greedy s ↔ s = {v | base v} := by
  have noEarlier {u v : Vertex n} (h : base v) (lt : label u < label v) : ¬ edge u v := by
    intro e
    rcases e with ⟨same, h'⟩ | ⟨_, h', tag⟩
    · have lo := lower_neighbor_aux u.2 v.2 h h'
      unfold label at lt
      rw [same] at lt
      omega
    · rw [tag] at h'
      exact (Nat.not_lt_of_ge h') h
  constructor
  · intro gs
    have allBase (v : Vertex n) (bv : base v) : v ∈ s :=
      (gs v).2 (fun _ _ lt => noEarlier bv lt)
    ext v
    change v ∈ s ↔ base v
    refine ⟨fun hs => ?_, allBase v⟩
    by_contra hb
    obtain ⟨u, bu, hl, e⟩ := earlier_neighbor v hb
    exact (gs v).1 hs u (allBase u bu) hl e
  · rintro rfl v
    change base v ↔ ∀ u, base u → label u < label v → ¬ edge u v
    refine ⟨fun bv _ _ lt => noEarlier bv lt, fun h => ?_⟩
    by_contra hb
    obtain ⟨u, bu, hl, e⟩ := earlier_neighbor v hb
    exact h u bu hl e

def retained {n : Nat} (seeds : Finset (Vertex n)) : Set (Vertex n) :=
  {v | v ∈ seeds ∨ (base v ∧ ∀ u ∈ seeds, ¬ edge v u)}

private theorem no_cross_to_base {n : Nat} {u v : Vertex n}
    (blocks : u.1 ≠ v.1) (b : base u) : ¬ edge u v := by
  rintro (⟨same, _⟩ | ⟨_, ht, _⟩)
  · exact blocks same
  · exact (Nat.not_lt_of_ge ht) b

private theorem missing_block {n : Nat} (seeds : Finset (Vertex n)) (h : seeds.card < n) :
    ∃ i : Fin n, ∀ u ∈ seeds, i ≠ u.1 := by
  classical
  let touched := seeds.image Prod.fst
  have ht : touched.card < n := lt_of_le_of_lt Finset.card_image_le h
  have hne : touched ≠ Finset.univ := by
    intro eq
    rw [eq, Finset.card_univ, Fintype.card_fin] at ht
    exact (lt_irrefl _) ht
  have missing : ∃ i : Fin n, i ∉ touched := by
    by_contra! hall
    exact hne (Finset.eq_univ_of_forall hall)
  obtain ⟨i, hi⟩ := missing
  exact ⟨i, fun u hu eq => hi (Finset.mem_image.mpr ⟨u, hu, eq.symm⟩)⟩

-- Fewer than n seeds miss a block. Its old base vertices survive, so its triangle cannot
-- be removed by any independent extension, even one chosen by an oracle instead of greedily.
theorem seeds_lower_bound {n : Nat} (seeds : Finset (Vertex n)) (first : Set (Vertex n))
    (hold : retained seeds ⊆ first) (ind : independent first) (two : bipartiteRest first) :
    n ≤ seeds.card := by
  by_contra! small
  obtain ⟨i, miss⟩ := missing_block seeds small
  have keep (a : Fin 5) (ha : a.val < 2) : (i, a) ∈ first :=
    hold (Or.inr ⟨ha, fun u hu => no_cross_to_base (miss u hu) ha⟩)
  have out (a b : Fin 5) (ha : a.val < 2) (e : within a b = true) : (i,b) ∉ first :=
    fun hb => ind _ (keep a ha) _ hb (Or.inl ⟨rfl, e⟩)
  have out2 := out 0 2 (by decide) (by decide)
  have out3 := out 0 3 (by decide) (by decide)
  have out4 := out 1 4 (by decide) (by decide)
  obtain ⟨c, good⟩ := two
  have h23 := good (i,2) (i,3) out2 out3 (Or.inl ⟨rfl, (by decide : within 2 3 = true)⟩)
  have h24 := good (i,2) (i,4) out2 out4 (Or.inl ⟨rfl, (by decide : within 2 4 = true)⟩)
  have h34 := good (i,3) (i,4) out3 out4 (Or.inl ⟨rfl, (by decide : within 3 4 = true)⟩)
  exact (by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b ≠ c → False) _ _ _ h23 h24 h34

private def pick (i : Nat) : Fin 5 := if i % 3 = 0 then 2 else if i % 3 = 1 then 4 else 3

private theorem pick_tag (i : Nat) : 2 ≤ (pick i).val := by
  unfold pick
  split
  · decide
  · split <;> decide

private theorem pick_color {n : Nat} (i : Fin n) : color (i, pick i.val) = 0 := by
  unfold color pick
  split <;> try split
  all_goals simp [localColor]; omega

private theorem within_zero (u v : Fin 5) (hu : u.val < 2) (hv : 2 ≤ v.val)
    (he : within u v = false) : localColor u = localColor v :=
  (by decide : ∀ a b : Fin 5, a.val < 2 → 2 ≤ b.val →
    within a b = false → localColor a = localColor b) u v hu hv he

private theorem triangle_edge (a b : Fin 5) (ha : 2 ≤ a.val) (hb : 2 ≤ b.val)
    (different : a ≠ b) : within a b = true :=
  (by decide : ∀ u v : Fin 5, 2 ≤ u.val → 2 ≤ v.val → u ≠ v → within u v = true) a b ha hb different

-- Taking the color-zero triangle vertex in each block attains the lower bound.
theorem seeds_bound_sharp (n : Nat) : ∃ (seeds : Finset (Vertex n)) (first : Set (Vertex n)),
    seeds.card = n ∧ retained seeds = first ∧ independent first ∧ bipartiteRest first := by
  classical
  let seedFor (i : Fin n) : Vertex n := (i, pick i.val)
  let seeds := (Finset.univ : Finset (Fin n)).image seedFor
  let first : Set (Vertex n) := {v | color v = 0}
  have card : seeds.card = n := by
    unfold seeds
    rw [Finset.card_image_of_injective _ (fun a b eq => congrArg Prod.fst eq),
      Finset.card_univ, Fintype.card_fin]
  refine ⟨seeds, first, card, ?_, ?_, ?_⟩
  · have seed_color (v : Vertex n) (hs : v ∈ seeds) : color v = 0 := by
      obtain ⟨i, _, eq⟩ := Finset.mem_image.mp hs
      rw [← eq]
      exact pick_color i
    apply Set.Subset.antisymm
    · intro v hv
      change v ∈ seeds ∨ (base v ∧ ∀ u ∈ seeds, ¬ edge v u) at hv
      change color v = 0
      rcases hv with hs | ⟨hb, safe⟩
      · exact seed_color v hs
      · have hs : seedFor v.1 ∈ seeds := Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, rfl⟩
        have he : within v.2 (pick v.1.val) = false := by
          cases e : within v.2 (pick v.1.val) with
          | false => rfl
          | true => exact (safe _ hs (Or.inl ⟨rfl, e⟩)).elim
        have hc := within_zero v.2 (pick v.1.val) hb (pick_tag _) he
        unfold color
        rw [hc]
        exact pick_color v.1
    · intro v hv
      change color v = 0 at hv
      change v ∈ seeds ∨ (base v ∧ ∀ u ∈ seeds, ¬ edge v u)
      by_cases h : base v
      · exact Or.inr ⟨h, fun u hu e => color_proper e (hv.trans (seed_color u hu).symm)⟩
      · left
        refine Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, Prod.ext rfl ?_⟩
        by_contra ne
        have he := triangle_edge (pick v.1.val) v.2 (pick_tag _) (Nat.le_of_not_lt h) ne
        have related : edge (seedFor v.1) v := Or.inl ⟨rfl, he⟩
        exact color_proper related ((pick_color v.1).trans hv.symm)
  · intro u hu v hv e
    exact color_proper e (hu.trans hv.symm)
  · refine ⟨fun v => color v == 1, ?_⟩
    intro u v hu hv e eq
    have hne := color_proper e
    have hlu := color_lt u
    have hlv := color_lt v
    change color u ≠ 0 at hu
    change color v ≠ 0 at hv
    simp only [beq_eq_decide] at eq
    have eu : color u = 1 ∨ color u = 2 := by omega
    have ev : color v = 1 ∨ color v = 2 := by omega
    rcases eu with h | h <;> rcases ev with k | k <;> simp_all

def survivingEdge {n : Nat} (removed u v : Vertex n) : Prop :=
  edge u v ∧ u ≠ removed ∧ v ≠ removed

private theorem reverse_walk {n : Nat} {removed u v : Vertex n}
    (p : Relation.ReflTransGen (survivingEdge removed) u v) :
    Relation.ReflTransGen (survivingEdge removed) v u := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.head ⟨edge_symm e.1, e.2.2, e.2.1⟩

private theorem local_routes : ∀ (bad : Option (Fin 5)) (a lane : Fin 5),
    some a ≠ bad → some lane ≠ bad → 2 ≤ lane.val →
    a = lane ∨ within a lane = true ∨
      ∃ middle : Fin 5, some middle ≠ bad ∧ within a middle = true ∧ within middle lane = true :=
  by decide +kernel

private theorem within_walk {n : Nat} {removed v : Vertex n} (alive : v ≠ removed)
    (lane : Fin 5) (large : 2 ≤ lane.val) (lane_ne : lane ≠ removed.2) :
    Relation.ReflTransGen (survivingEdge removed) v (v.1, lane) := by
  let bad : Option (Fin 5) := if v.1 = removed.1 then some removed.2 else none
  have keep (a : Fin 5) (h : some a ≠ bad) : (v.1,a) ≠ removed := by
    intro eq
    have hi := congrArg (fun w : Vertex n => w.1) eq
    have ha := congrArg (fun w : Vertex n => w.2) eq
    change v.1 = removed.1 at hi
    change a = removed.2 at ha
    apply h
    rw [ha, show bad = some removed.2 by simp [bad, hi]]
  have local_alive : some v.2 ≠ bad := by
    by_cases block : v.1 = removed.1
    · intro h
      rw [show bad = some removed.2 by simp [bad, block]] at h
      exact alive (Prod.ext block (Option.some.inj h))
    · simp [bad, block]
  have local_lane : some lane ≠ bad := by
    by_cases block : v.1 = removed.1 <;> simp [bad, block, lane_ne]
  rcases local_routes bad v.2 lane local_alive local_lane large with same | direct | ⟨mid, safe, h₁, h₂⟩
  · have eq : v = (v.1, lane) := Prod.ext rfl same
    rw [← eq]
  · exact .single ⟨Or.inl ⟨rfl, direct⟩, alive, keep lane local_lane⟩
  · have leg : Relation.ReflTransGen (survivingEdge removed) v (v.1, mid) :=
      .single ⟨Or.inl ⟨rfl, h₁⟩, alive, keep mid safe⟩
    exact leg.tail ⟨Or.inl ⟨rfl, h₂⟩, keep mid safe, keep lane local_lane⟩

private theorem lane_walk_east {n : Nat} (removed : Vertex n) (lane : Fin 5)
    (large : 2 ≤ lane.val) (lane_ne : lane ≠ removed.2) (d : Nat) (i j : Fin n)
    (steps : j.val = i.val + d) :
    Relation.ReflTransGen (survivingEdge removed) (i, lane) (j, lane) := by
  have alive (k : Fin n) : (k,lane) ≠ removed := fun eq => lane_ne (congrArg Prod.snd eq)
  induction d generalizing i j with
  | zero =>
    have same : i = j := Fin.ext (by omega)
    rw [same]
  | succ d ih =>
    let prev : Fin n := ⟨j.val - 1, by omega⟩
    have towards : prev.val = i.val + d := by dsimp [prev]; omega
    have next : prev.val + 1 = j.val := by dsimp [prev]; omega
    exact (ih i prev towards).tail ⟨Or.inr ⟨Or.inl next, large, rfl⟩, alive prev, alive j⟩

-- A surviving triangle lane connects all blocks after deletion of any one vertex.
theorem connected_without_vertex {n : Nat} (removed u v : Vertex n)
    (hu : u ≠ removed) (hv : v ≠ removed) :
    Relation.ReflTransGen (survivingEdge removed) u v := by
  let lane : Fin 5 := if removed.2 = 2 then 3 else 2
  have large : 2 ≤ lane.val := by
    unfold lane
    split <;> decide
  have lane_ne : lane ≠ removed.2 := by
    by_cases eq : removed.2 = 2
    · simp [lane, eq]
    · simpa [lane, eq] using Ne.symm eq
  have across : Relation.ReflTransGen (survivingEdge removed) (u.1, lane) (v.1, lane) := by
    by_cases order : u.1.val ≤ v.1.val
    · exact lane_walk_east removed lane large lane_ne (v.1.val - u.1.val) u.1 v.1 (by omega)
    · exact reverse_walk (lane_walk_east removed lane large lane_ne (u.1.val - v.1.val) v.1 u.1 (by omega))
  exact (within_walk hu lane large lane_ne).trans (across.trans (reverse_walk (within_walk hv lane large lane_ne)))

-- With a proper coloring's first class before all other vertices, greedy includes it.
theorem grouped_color_remainder {n : Nat} (adj : Fin n → Fin n → Prop) (c : Fin n → Fin 3)
    (proper : ∀ u v, adj u v → c u ≠ c v)
    (ordered : ∀ u v, c u = 0 → c v ≠ 0 → u < v)
    (s : Set (Fin n)) (isGreedy : ∀ v, v ∈ s ↔ ∀ u ∈ s, u < v → ¬ adj u v) :
    (∀ v, c v = 0 → v ∈ s) ∧
      ∃ b : Fin n → Bool, ∀ u v, u ∉ s → v ∉ s → adj u v → b u ≠ b v := by
  have chosen (v : Fin n) (hc : c v = 0) : v ∈ s := by
    apply (isGreedy v).mpr
    intro u _ earlier e
    by_cases h : c u = 0
    · exact proper u v e (h.trans hc.symm)
    · exact (not_lt_of_ge (le_of_lt (ordered v u hc h))) earlier
  refine ⟨chosen, fun v => c v == 1, ?_⟩
  intro u v hu hv e
  exact (by decide : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b → (a == 1) ≠ (b == 1))
    (c u) (c v) (fun h => hu (chosen u h)) (fun h => hv (chosen v h)) (proper u v e)

end EqualBench.GreedyRepair
