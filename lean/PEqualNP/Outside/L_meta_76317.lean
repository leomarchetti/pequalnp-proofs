import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76317.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.and, [1, 18]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.and, [5, 22]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.or, [2, 24]⟩, ⟨GateOp.or, [20, 25]⟩, ⟨GateOp.or, [21, 26]⟩, ⟨GateOp.or, [23, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_76317.Helpers

theorem PEqualNP.Outside.L_meta_76317 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45240547305 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76317.Helpers.witness, ?_, by decide +kernel, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_76317.Helpers.witness]
