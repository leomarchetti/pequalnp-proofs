import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75146.Helpers

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

end PEqualNP.Outside.L_meta_75146.Helpers

theorem PEqualNP.Outside.L_meta_75146 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33074405 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75146.Helpers.witness, ?_, by decide +kernel, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_75146.Helpers.witness]
