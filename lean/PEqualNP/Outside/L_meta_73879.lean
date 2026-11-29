import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73879.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [9, 16]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_73879.Helpers

theorem PEqualNP.Outside.L_meta_73879 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690153 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73879.Helpers.witness, ?_, by decide +kernel, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_73879.Helpers.witness]
