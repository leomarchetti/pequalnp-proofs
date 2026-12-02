import PEqualNP.Defs
open scoped BigOperators
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_7318 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4189499044 : Nat) + (397531197 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  dsimp only at h
  rcases h with ⟨cover, hcard, hcov⟩
  let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
  let vec : Nat → (Fin 6 → Bool) := fun k i => Nat.testBit k i.val
  let fCodes : List Nat := [7, 9, 10, 17, 18, 20, 24, 27, 30, 34, 37, 43, 46, 48, 55, 57, 58]
  let sepCodes : List Nat := [0, 3, 14, 19, 22, 22, 26, 19, 22, 39, 39, 39, 39, 54, 39, 63, 63, 3, 0, 8, 25, 26, 25, 25, 25, 26, 42, 45, 41, 45, 49, 63, 41, 59, 14, 8, 0, 26, 26, 26, 26, 26, 26, 42, 45, 42, 42, 50, 63, 59, 42, 19, 25, 26, 0, 19, 16, 25, 25, 26, 51, 49, 59, 63, 49, 51, 49, 59, 22, 26, 26, 19, 0, 22, 26, 26, 26, 50, 54, 59, 62, 50, 54, 59, 50, 22, 25, 26, 16, 22, 0, 16, 26, 22, 54, 4, 63, 62, 16, 54, 61, 62, 26, 25, 26, 25, 26, 16, 0, 26, 26, 50, 61, 59, 62, 16, 63, 25, 26, 19, 25, 26, 25, 26, 26, 26, 0, 26, 59, 63, 59, 63, 59, 63, 59, 59, 22, 26, 26, 26, 26, 22, 26, 26, 0, 62, 63, 63, 62, 62, 63, 63, 62, 39, 42, 42, 51, 50, 54, 50, 59, 62, 0, 39, 42, 42, 50, 54, 59, 50, 39, 45, 45, 49, 54, 4, 61, 63, 63, 39, 0, 45, 45, 49, 39, 61, 63, 39, 41, 42, 59, 59, 63, 59, 59, 63, 42, 45, 0, 42, 59, 63, 59, 59, 39, 45, 42, 63, 62, 62, 62, 63, 62, 42, 45, 42, 0, 62, 63, 63, 62, 54, 49, 50, 49, 50, 16, 16, 59, 62, 50, 49, 59, 62, 0, 54, 49, 50, 39, 63, 63, 51, 54, 54, 63, 63, 63, 54, 39, 63, 63, 54, 0, 63, 63, 63, 41, 59, 49, 59, 61, 25, 59, 63, 59, 61, 59, 63, 49, 63, 0, 59, 63, 59, 42, 59, 50, 62, 26, 59, 62, 50, 63, 59, 62, 50, 63, 59, 0]
  let f : Fin 17 → (Fin 6 → Bool) := fun a => vec (fCodes.getD a.val 0)
  let sep : Fin 17 → Fin 17 → (Fin 6 → Bool) := fun a b => vec (sepCodes.getD (a.val * 17 + b.val) 0)
  have hf_true : ∀ a : Fin 17, Nat.testBit ((4189499044 : Nat) + (397531197 : Nat) * 4294967296) (code (f a)) = true := by
    decide +kernel
  have hsep_ok : ∀ a b : Fin 17, a ≠ b →
      (∀ i : Fin 6, f a i = f b i → sep a b i = f a i) ∧
      Nat.testBit ((4189499044 : Nat) + (397531197 : Nat) * 4294967296) (code (sep a b)) = false := by
    decide +kernel
  have hex : ∀ a : Fin 17,
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if f a i then 1 else 0) :=
    fun a => (hcov (f a)).mp (hf_true a)
  classical
  let pick : Fin 17 → (Fin 6 → Fin 3) := fun a => Classical.choose (hex a)
  have hpick_mem : ∀ a ∈ (Finset.univ : Finset (Fin 17)), pick a ∈ cover :=
    fun a _ => (Classical.choose_spec (hex a)).1
  have hpick_in : ∀ a : Fin 17, ∀ i : Fin 6,
      pick a i = (2 : Fin 3) ∨ pick a i = (if f a i then 1 else 0) :=
    fun a => (Classical.choose_spec (hex a)).2
  have hinj : Set.InjOn pick ↑(Finset.univ : Finset (Fin 17)) := by
    intro a _ b _ hab
    by_contra hne
    obtain ⟨hz_eq, hz_false⟩ := hsep_ok a b hne
    have hz_in : ∀ i : Fin 6, pick a i = (2 : Fin 3) ∨ pick a i = (if sep a b i then 1 else 0) := by
      intro i
      rcases hpick_in a i with h2 | ha_i
      · exact Or.inl h2
      · rcases hpick_in b i with h2 | hb_i
        · rw [← hab] at h2
          exact Or.inl h2
        · rw [← hab] at hb_i
          have hbit : (if f a i then (1 : Fin 3) else 0) = (if f b i then 1 else 0) := ha_i.symm.trans hb_i
          have hfab : f a i = f b i := by
            cases hfa : f a i <;> cases hfb : f b i <;> simp [hfa, hfb] at hbit ⊢
          rw [hz_eq i hfab]
          exact Or.inr ha_i
    have hz_true : Nat.testBit ((4189499044 : Nat) + (397531197 : Nat) * 4294967296) (code (sep a b)) = true :=
      (hcov (sep a b)).mpr ⟨pick a, hpick_mem a (Finset.mem_univ a), hz_in⟩
    rw [hz_true] at hz_false
    exact Bool.noConfusion hz_false
  have hle : (Finset.univ : Finset (Fin 17)).card ≤ cover.card :=
    Finset.card_le_card_of_injOn pick hpick_mem hinj
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega
