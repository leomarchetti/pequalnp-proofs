import PEqualNP.Defs
open scoped BigOperators
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_3740 :
  ¬ (
    let rel : Finset (Fin 5 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 13, 18, 19, 28, 29, 30, 31} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 5 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
      @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel)
:= by
  let rel : Finset (Fin 5 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 13, 18, 19, 28, 29, 30, 31} : Finset Nat) ↔ (0 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 5 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
    @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  change ¬ (hull 2 rel = rel)
  let x : Fin 5 → Bool := ![false, false, true, true, false]
  let a : Fin 5 → Bool := ![false, false, true, false, false]
  let b : Fin 5 → Bool := ![false, true, true, false, false]
  let d : Fin 5 → Bool := ![false, true, true, true, false]
  let support : Finset (Fin 5 → Bool) := {a, b, d}
  let c : (Fin 5 → Bool) → ZMod 2 := fun p => if p ∈ support then 1 else 0
  have hs : support ⊆ rel := by
    intro p hp
    simp only [support, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    all_goals
      simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
      decide +kernel
  have hx : x ∈ hull 2 rel := by
    letI : DecidablePred (InHull 2 rel) := fun p => Classical.propDecidable (InHull 2 rel p)
    unfold hull
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change InHull 2 rel x
    refine ⟨c, ?_, ?_⟩
    · calc
        (∑ p ∈ rel, c p) = ∑ p ∈ support, c p :=
          (Finset.sum_subset hs (by intro p _ hp; simp [c, hp])).symm
        _ = 1 := by decide +kernel
    · intro i
      calc
        (∑ p ∈ rel, c p * bit 2 (p i)) = ∑ p ∈ support, c p * bit 2 (p i) :=
          (Finset.sum_subset hs (by intro p _ hp; simp [c, hp])).symm
        _ = bit 2 (x i) := by
          fin_cases i <;> decide +kernel
  have hx_not : x ∉ rel := by
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
    decide +kernel
  intro eq
  exact hx_not (eq ▸ hx)
