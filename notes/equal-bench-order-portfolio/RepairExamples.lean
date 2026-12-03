import PortfolioWitness
import RepairFamily

namespace EqualBench.GreedyRepair.Examples

open PEqualNP.UniformTemplate EqualBench.OrderPortfolio EqualBench.OrderPortfolio.Witness

private def queueBfs (n mask : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel+1, u :: rest, seen =>
      let fresh := (List.range n).filter (fun v => adj mask u v && !seen.contains v)
      queueBfs n mask fuel (rest ++ fresh) (seen ++ fresh)

private def blocks0 : ReplayState := (0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0)

private def blocks8 : ReplayState := (0xfffffffffffffffffffffffff, 0x18c6318c6318c6318c6318c63, 0x18c6318c6318c6318c6318c63, 0x0, 0x0, 0x0, 0x0)

private def blocks16 : ReplayState := (0xfffffffffffffffffffffffff, 0x18c6318c6318c6318c6318c63, 0x19c6719c6719c6719c6719c67, 0x1a0681a0681a0681a0681a068, 0x40100401004010040100401, 0x0, 0x0)

private def blocks24 : ReplayState := (0xfffffffffffffffffffffffff, 0x18c6318c6318c6318c6318c63, 0x1bc6f1bc6f1bc6f1bc6f1bc6f, 0x1c4711c4711c4711c4711c471, 0x4190641906419064190641906, 0x200802008020080200802008, 0x0)

private def blocks32 : ReplayState := (0xfffffffffffffffffffffffff, 0x18c6318c6318c6318c6318c63, 0x3fcff3fcff3fcff3fcff3fcff, 0x0, 0x0, 0x0, 0x0)

private def blocks40 : ReplayState := (0xfffffffffffffffffffffffff, 0x18c6318c6318c6318c6318c63, 0x7fdff7fdff7fdff7fdff7fdff, 0x88e2388e2388e2388e2388e23, 0x100401004010040100401004, 0x0, 0x0)

private def blocks45 : ReplayState := (0xfffffffffffffffffffffffff, 0x18c6318c6318c6318c6318c63, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0)

private theorem blockh0 : replay 10 31948189729722 8 blocks0 = blocks8 := by decide +kernel

private theorem blockh8 : replay 10 31948189729722 8 blocks8 = blocks16 := by decide +kernel

private theorem blockh16 : replay 10 31948189729722 8 blocks16 = blocks24 := by decide +kernel

private theorem blockh24 : replay 10 31948189729722 8 blocks24 = blocks32 := by decide +kernel

private theorem blockh32 : replay 10 31948189729722 8 blocks32 = blocks40 := by decide +kernel

private theorem blockh40 : replay 10 31948189729722 5 blocks40 = blocks45 := by decide +kernel

private theorem blockfixed : replay 10 31948189729722 1 blocks45 = blocks45 := by decide +kernel

private theorem blockprefix : replay 10 31948189729722 45 blocks0 = blocks45 := by
  calc
    replay 10 31948189729722 45 blocks0 = replay 10 31948189729722 37 blocks8 := replay_advance (a := 8) (b := 37) blockh0
    _ = replay 10 31948189729722 29 blocks16 := replay_advance (a := 8) (b := 29) blockh8
    _ = replay 10 31948189729722 21 blocks24 := replay_advance (a := 8) (b := 21) blockh16
    _ = replay 10 31948189729722 13 blocks32 := replay_advance (a := 8) (b := 13) blockh24
    _ = replay 10 31948189729722 5 blocks40 := replay_advance (a := 8) (b := 5) blockh32
    _ = replay 10 31948189729722 0 blocks45 := replay_advance (a := 5) (b := 0) blockh40
    _ = blocks45 := rfl

private theorem blockout : (replayOutput 10 31948189729722 blocks45 == 2 ^ (10 ^ 2) - 1) = false := by decide +kernel

private theorem blockanswer : answer 10 2 31948189729722 candidate = false :=
  replay_after_fixed (elapsed := 11999) (by decide) rfl (by decide) blockprefix blockfixed blockout

private def groupeds0 : ReplayState := (0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0)

private def groupeds8 : ReplayState := (0x0, 0x0, 0x0, 0x3c0f03c0f03c0f03c0f03c0f, 0x1c0701c0701c0701c0701c070, 0xe0380e0380e0380e0380e0380, 0xfffffffffffffffffffffffff)

private theorem groupedh0 : replay 10 8528501088448 8 groupeds0 = groupeds8 := by decide +kernel

private theorem groupedfixed : replay 10 8528501088448 1 groupeds8 = groupeds8 := by decide +kernel

private theorem groupedprefix : replay 10 8528501088448 8 groupeds0 = groupeds8 := by
  calc
    replay 10 8528501088448 8 groupeds0 = replay 10 8528501088448 0 groupeds8 := replay_advance (a := 8) (b := 0) groupedh0
    _ = groupeds8 := rfl

private theorem groupedout : (replayOutput 10 8528501088448 groupeds8 == 2 ^ (10 ^ 2) - 1) = true := by decide +kernel

private theorem groupedanswer : answer 10 2 8528501088448 candidate = true :=
  replay_after_fixed (elapsed := 11999) (by decide) rfl (by decide) groupedprefix groupedfixed groupedout

private def bfss0 : ReplayState := (0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0)

private def bfss8 : ReplayState := (0x0, 0x0, 0x0, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0x8180206008180206008180206008180206008180206008180206008180206008180206008180206, 0x1200048001200048001200048001200048001200048001200048001200048001200048001200048, 0x0)

private def bfss16 : ReplayState := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xc20830820c20830820c20830820c20830820c20830820c20830820c20830820c20830820c2083082, 0x40001000040001000040001000040001000040001000040001000040001000040001000040001, 0x70001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c, 0x0)

private def bfss24 : ReplayState := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xc28c30a30c28c30a30c28c30a30c28c30a30c28c30a30c28c30a30c28c30a30c28c30a30c28c30a3, 0xc09030240c09030240c09030240c09030240c09030240c09030240c09030240c09030240c0903024, 0x40001000040001000040001000040001000040001000040001000040001000040001000040001, 0x68001a00068001a00068001a00068001a00068001a00068001a00068001a00068001a00068001a, 0x0)

private def bfss32 : ReplayState := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xc29c30a70c29c30a70c29c30a70c29c30a70c29c30a70c29c30a70c29c30a70c29c30a70c29c30a7, 0xc2a030a80c2a030a80c2a030a80c2a030a80c2a030a80c2a030a80c2a030a80c2a030a80c2a030a8, 0x40001000040001000040001000040001000040001000040001000040001000040001000040001, 0x580016000580016000580016000580016000580016000580016000580016000580016000580016, 0x0)

private def bfss40 : ReplayState := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xc2bc30af0c2bc30af0c2bc30af0c2bc30af0c2bc30af0c2bc30af0c2bc30af0c2bc30af0c2bc30af, 0xc0e030380c0e030380c0e030380c0e030380c0e030380c0e030380c0e030380c0e030380c0e03038, 0x40001000040001000040001000040001000040001000040001000040001000040001000040001, 0x0, 0x0)

private def bfss48 : ReplayState := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xc2fc30bf0c2fc30bf0c2fc30bf0c2fc30bf0c2fc30bf0c2fc30bf0c2fc30bf0c2fc30bf0c2fc30bf, 0xc30430c10c30430c10c30430c10c30430c10c30430c10c30430c10c30430c10c30430c10c30430c1, 0x80002000080002000080002000080002000080002000080002000080002000080002000080002, 0x0, 0x0)

private def bfss56 : ReplayState := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xc3fc30ff0c3fc30ff0c3fc30ff0c3fc30ff0c3fc30ff0c3fc30ff0c3fc30ff0c3fc30ff0c3fc30ff, 0x28484a12128484a12128484a12128484a12128484a12128484a12128484a12128484a12128484a121, 0x0, 0x0, 0x0)

private def bfss64 : ReplayState := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xc7fc31ff0c7fc31ff0c7fc31ff0c7fc31ff0c7fc31ff0c7fc31ff0c7fc31ff0c7fc31ff0c7fc31ff, 0x4a04128104a04128104a04128104a04128104a04128104a04128104a04128104a04128104a041281, 0x0, 0x0, 0x0)

private def bfss72 : ReplayState := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xcffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff, 0x0, 0x0, 0x0, 0x0)

private def bfss80 : ReplayState := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xcffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff, 0x8530614c18530614c18530614c18530614c18530614c18530614c18530614c18530614c18530614c1, 0x10c18430610c18430610c18430610c18430610c18430610c18430610c18430610c18430610c184306, 0x80e02038080e02038080e02038080e02038080e02038080e02038080e02038080e02038080e02038, 0x0)

private def bfss83 : ReplayState := (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xc28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a10c28430a1, 0xcffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff0cffc33ff, 0x8530614c18530614c18530614c18530614c18530614c18530614c18530614c18530614c18530614c1, 0x30c18c30630c18c30630c18c30630c18c30630c18c30630c18c30630c18c30630c18c30630c18c306, 0x4a0e128384a0e128384a0e128384a0e128384a0e128384a0e128384a0e128384a0e128384a0e12838, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)

private theorem bfsh0 : replay 18 10704428474276271730522418520867855994899990907 8 bfss0 = bfss8 := by decide +kernel

private theorem bfsh8 : replay 18 10704428474276271730522418520867855994899990907 8 bfss8 = bfss16 := by decide +kernel

private theorem bfsh16 : replay 18 10704428474276271730522418520867855994899990907 8 bfss16 = bfss24 := by decide +kernel

private theorem bfsh24 : replay 18 10704428474276271730522418520867855994899990907 8 bfss24 = bfss32 := by decide +kernel

private theorem bfsh32 : replay 18 10704428474276271730522418520867855994899990907 8 bfss32 = bfss40 := by decide +kernel

private theorem bfsh40 : replay 18 10704428474276271730522418520867855994899990907 8 bfss40 = bfss48 := by decide +kernel

private theorem bfsh48 : replay 18 10704428474276271730522418520867855994899990907 8 bfss48 = bfss56 := by decide +kernel

private theorem bfsh56 : replay 18 10704428474276271730522418520867855994899990907 8 bfss56 = bfss64 := by decide +kernel

private theorem bfsh64 : replay 18 10704428474276271730522418520867855994899990907 8 bfss64 = bfss72 := by decide +kernel

private theorem bfsh72 : replay 18 10704428474276271730522418520867855994899990907 8 bfss72 = bfss80 := by decide +kernel

private theorem bfsh80 : replay 18 10704428474276271730522418520867855994899990907 3 bfss80 = bfss83 := by decide +kernel

private theorem bfsfixed : replay 18 10704428474276271730522418520867855994899990907 1 bfss83 = bfss83 := by decide +kernel

private theorem bfsprefix : replay 18 10704428474276271730522418520867855994899990907 83 bfss0 = bfss83 := by
  calc
    replay 18 10704428474276271730522418520867855994899990907 83 bfss0 = replay 18 10704428474276271730522418520867855994899990907 75 bfss8 := replay_advance (a := 8) (b := 75) bfsh0
    _ = replay 18 10704428474276271730522418520867855994899990907 67 bfss16 := replay_advance (a := 8) (b := 67) bfsh8
    _ = replay 18 10704428474276271730522418520867855994899990907 59 bfss24 := replay_advance (a := 8) (b := 59) bfsh16
    _ = replay 18 10704428474276271730522418520867855994899990907 51 bfss32 := replay_advance (a := 8) (b := 51) bfsh24
    _ = replay 18 10704428474276271730522418520867855994899990907 43 bfss40 := replay_advance (a := 8) (b := 43) bfsh32
    _ = replay 18 10704428474276271730522418520867855994899990907 35 bfss48 := replay_advance (a := 8) (b := 35) bfsh40
    _ = replay 18 10704428474276271730522418520867855994899990907 27 bfss56 := replay_advance (a := 8) (b := 27) bfsh48
    _ = replay 18 10704428474276271730522418520867855994899990907 19 bfss64 := replay_advance (a := 8) (b := 19) bfsh56
    _ = replay 18 10704428474276271730522418520867855994899990907 11 bfss72 := replay_advance (a := 8) (b := 11) bfsh64
    _ = replay 18 10704428474276271730522418520867855994899990907 3 bfss80 := replay_advance (a := 8) (b := 3) bfsh72
    _ = replay 18 10704428474276271730522418520867855994899990907 0 bfss83 := replay_advance (a := 3) (b := 0) bfsh80
    _ = bfss83 := rfl

private theorem bfsout : (replayOutput 18 10704428474276271730522418520867855994899990907 bfss83 == 2 ^ (18 ^ 2) - 1) = true := by decide +kernel

private theorem bfsanswer : answer 18 2 10704428474276271730522418520867855994899990907 candidate = true :=
  replay_after_fixed (elapsed := 38879) (by decide) rfl (by decide) bfsprefix bfsfixed bfsout

private def triangles0 : ReplayState := (0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0)

private def triangles4 : ReplayState := (0x0, 0x0, 0x0, 0x49, 0x92, 0x124, 0x1ff)

private theorem triangleh0 : replay 3 7 4 triangles0 = triangles4 := by decide +kernel

private theorem trianglefixed : replay 3 7 1 triangles4 = triangles4 := by decide +kernel

private theorem triangleprefix : replay 3 7 4 triangles0 = triangles4 := by
  calc
    replay 3 7 4 triangles0 = replay 3 7 0 triangles4 := replay_advance (a := 4) (b := 0) triangleh0
    _ = triangles4 := rfl

private theorem triangleout : (replayOutput 3 7 triangles4 == 2 ^ (3 ^ 2) - 1) = true := by decide +kernel

private theorem triangleanswer : answer 3 2 7 candidate = true :=
  replay_after_fixed (elapsed := 1079) (by decide) rfl (by decide) triangleprefix trianglefixed triangleout

private def prisms0 : ReplayState := (0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0)

private def prisms7 : ReplayState := (0x0, 0x0, 0x0, 0x451451451, 0x8a28a28a2, 0x30c30c30c, 0xfffffffff)

private theorem prismh0 : replay 6 29327 7 prisms0 = prisms7 := by decide +kernel

private theorem prismfixed : replay 6 29327 1 prisms7 = prisms7 := by decide +kernel

private theorem prismprefix : replay 6 29327 7 prisms0 = prisms7 := by
  calc
    replay 6 29327 7 prisms0 = replay 6 29327 0 prisms7 := replay_advance (a := 7) (b := 0) prismh0
    _ = prisms7 := rfl

private theorem prismout : (replayOutput 6 29327 prisms7 == 2 ^ (6 ^ 2) - 1) = true := by decide +kernel

private theorem prismanswer : answer 6 2 29327 candidate = true :=
  replay_after_fixed (elapsed := 4319) (by decide) rfl (by decide) prismprefix prismfixed prismout

private def groupOrder : List Nat := [1, 2, 5, 9, 3, 6, 7, 0, 4, 8]

private def traversal18 : List Nat := [0, 4, 7, 11, 14, 8, 15, 3, 10, 1, 12, 17, 6, 5, 16, 13, 2, 9]

private theorem block_colored : threeCol 10 31948189729722 = true := by
  unfold threeCol
  exact List.any_eq_true.mpr ⟨16229, List.mem_range.mpr (by decide), by decide +kernel⟩

-- The first example uses the same adjacency as the general two-block family.
theorem two_blocks_grouped :
    (∀ u v : Vertex 2, adj 31948189729722 (label u) (label v) = true ↔ edge u v) ∧
    threeCol 10 31948189729722 = true ∧ answer 10 2 31948189729722 candidate = false ∧
    groupOrder.Nodup ∧ groupOrder.length = 10 ∧ (∀ i : Fin 10, groupOrder.getD i.val 10 < 10) ∧
    (∀ i j : Fin 10, adj 8528501088448 i.val j.val = adj 31948189729722 (groupOrder.getD i.val 10) (groupOrder.getD j.val 10)) ∧
    answer 10 2 8528501088448 candidate = true := by
  refine ⟨?_, block_colored, blockanswer, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, groupedanswer⟩
  unfold edge label
  decide +kernel

-- The original 18-vertex rejection is checked by OrderPortfolio.Witness.dihedral_witness.
theorem bfs18_recovers :
    queueBfs 18 809105084763195980874601769255278713252218944 18 [0] [0] = traversal18 ∧
    traversal18.Nodup ∧ traversal18.length = 18 ∧ (∀ i : Fin 18, traversal18.getD i.val 18 < 18) ∧
    (∀ i j : Fin 18, adj 10704428474276271730522418520867855994899990907 i.val j.val = adj 809105084763195980874601769255278713252218944 (traversal18.getD i.val 18) (traversal18.getD j.val 18)) ∧
    answer 18 2 10704428474276271730522418520867855994899990907 candidate = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, bfsanswer⟩

theorem triangle_prism_accepted : answer 3 2 7 candidate = true ∧ answer 6 2 29327 candidate = true :=
  ⟨triangleanswer, prismanswer⟩

end EqualBench.GreedyRepair.Examples
