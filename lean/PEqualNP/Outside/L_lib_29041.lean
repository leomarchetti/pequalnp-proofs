import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29041

def walk (succ : List ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => succ.getD (walk succ a i) 0

def arcOk (N : List (List ℕ)) (E : List (ℕ × ℕ)) (v w : ℕ) : Bool :=
  (N.getD v []).contains w || E.contains (v, w)

def check (N : List (List ℕ)) (n : ℕ) (E : List (ℕ × ℕ)) (succ : List ℕ) (a b : ℕ)
    (Sa Sb : List ℕ) : Bool :=
  Sa.contains a && Sb.contains b &&
  Sa.all (fun v => v < n && Sa.contains (succ.getD v 0) && arcOk N E v (succ.getD v 0)) &&
  Sb.all (fun v => v < n && Sb.contains (succ.getD v 0) && arcOk N E v (succ.getD v 0)) &&
  Sa.all (fun x => !Sb.contains x)

theorem walk_mem (succ : List ℕ) (a : ℕ) (S : List ℕ) (ha : a ∈ S)
    (hS : ∀ v ∈ S, succ.getD v 0 ∈ S) : ∀ i, walk succ a i ∈ S := by
  intro i
  induction i with
  | zero => exact ha
  | succ i ih => exact hS _ ih

theorem finish (M N : List (List ℕ)) (n : ℕ)
    (hN : ∀ v, v < n → ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 [])
    (succ : List ℕ) (a b : ℕ) (Sa Sb : List ℕ)
    (h : check N n E succ a b Sa Sb = true) :
    ∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hA⟩, hB⟩, hD⟩ := h
  have mem : ∀ {l : List ℕ} {x : ℕ}, l.contains x = true → x ∈ l := fun h => by simpa using h
  have arc : ∀ v, v < n → arcOk N E v (succ.getD v 0) = true → succ.getD v 0 ∈ M.getD v [] := by
    intro v hv hok
    simp only [arcOk, Bool.or_eq_true] at hok
    rcases hok with h1 | h1
    · exact hN v hv _ (mem h1)
    · exact hE (v, succ.getD v 0) (by simpa using h1)
  have close : ∀ (S : List ℕ),
      (∀ x ∈ S, (decide (x < n) = true ∧ S.contains (succ.getD x 0) = true) ∧
        arcOk N E x (succ.getD x 0) = true) →
      ∀ v ∈ S, v < n ∧ succ.getD v 0 ∈ S ∧ arcOk N E v (succ.getD v 0) = true := by
    intro S hS v hv
    have := hS v hv
    exact ⟨of_decide_eq_true this.1.1, mem this.1.2, this.2⟩
  have cA := close Sa hA
  have cB := close Sb hB
  have wA := walk_mem succ a Sa (mem ha) (fun v hv => (cA v hv).2.1)
  have wB := walk_mem succ b Sb (mem hb) (fun v hv => (cB v hv).2.1)
  refine ⟨walk succ a, walk succ b, rfl, rfl, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · exact arc _ (cA _ (wA i)).1 (cA _ (wA i)).2.2
  · exact arc _ (cB _ (wB i)).1 (cB _ (wB i)).2.2
  · have hx := hD _ (wA i)
    have hy : walk succ b j ∈ Sb := wB j
    rw [← hij] at hy
    simp at hx
    exact hx hy

theorem extra_arc (L K : List ℕ) (hK : K.length ≤ 2) (h3 : 3 ≤ L.toFinset.card) :
    ∃ w ∈ L, w ∉ K := by
  by_contra hno
  push_neg at hno
  have hsub : L.toFinset ⊆ K.toFinset := by
    intro x hx
    simp only [List.mem_toFinset] at hx ⊢
    exact hno x hx
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le K
  omega

def base : List (List ℕ) := [[1, 7, 8], [2, 5], [1, 3, 5], [1, 4, 5], [0, 1, 5], [1, 2, 6], [0, 1], [2, 3], [7, 9], [1, 7]]

end PEqualNP.Outside.L_lib_29041

open PEqualNP.Outside.L_lib_29041

theorem PEqualNP.Outside.L_lib_29041 : (let N : List (List ℕ) := [[1, 7, 8], [2, 5], [1, 3, 5], [1, 4, 5], [0, 1, 5], [1, 2, 6], [0, 1], [2, 3], [7, 9], [1, 7]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 10 → ∀ w ∈ base.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  obtain ⟨w1, hw1, hn1⟩ := extra_arc (M.getD 1 []) [2, 5] (by decide) (hM 1 (by decide)).2.2
  have hb1 := (hM 1 (by decide)).2.1 w1 hw1
  have hc1 : w1 = 0 ∨ w1 = 1 ∨ w1 = 2 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 7 ∨ w1 = 8 ∨ w1 = 9 := by omega
  rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    exact finish M base 10 hN [(1, 0)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw1) [1, 0, 3, 5, 0, 2, 0, 0, 0, 0] 0 3 [0, 1] [3, 5, 2] (by decide +kernel)
  · exact (hb1.2 rfl).elim
  · exact (hn1 (by decide)).elim
  ·
    exact finish M base 10 hN [(1, 3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw1) [7, 3, 5, 1, 0, 2, 0, 2, 0, 0] 0 3 [0, 7, 2, 5] [3, 1] (by decide +kernel)
  ·
    exact finish M base 10 hN [(1, 4)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw1) [1, 4, 3, 5, 0, 2, 0, 0, 0, 0] 0 3 [0, 1, 4] [3, 5, 2] (by decide +kernel)
  · exact (hn1 (by decide)).elim
  ·
    exact finish M base 10 hN [(1, 6)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw1) [1, 6, 3, 5, 0, 2, 0, 0, 0, 0] 0 3 [0, 1, 6] [3, 5, 2] (by decide +kernel)
  ·
    obtain ⟨w7, hw7, hn7⟩ := extra_arc (M.getD 7 []) [2, 3] (by decide) (hM 7 (by decide)).2.2
    have hb7 := (hM 7 (by decide)).2.1 w7 hw7
    have hc7 : w7 = 0 ∨ w7 = 1 ∨ w7 = 2 ∨ w7 = 3 ∨ w7 = 4 ∨ w7 = 5 ∨ w7 = 6 ∨ w7 = 7 ∨ w7 = 8 ∨ w7 = 9 := by omega
    rcases hc7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      exact finish M base 10 hN [(1, 7), (7, 0)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw1 | exact hw7) [7, 2, 1, 1, 0, 0, 0, 0, 0, 0] 0 3 [0, 7] [3, 1, 2] (by decide +kernel)
    ·
      exact finish M base 10 hN [(1, 7), (7, 1)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw1 | exact hw7) [1, 7, 3, 5, 0, 2, 0, 1, 0, 0] 0 3 [0, 1, 7] [3, 5, 2] (by decide +kernel)
    · exact (hn7 (by decide)).elim
    · exact (hn7 (by decide)).elim
    ·
      exact finish M base 10 hN [(1, 7), (7, 4)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw1 | exact hw7) [7, 2, 1, 1, 0, 0, 0, 4, 0, 0] 0 3 [0, 7, 4] [3, 1, 2] (by decide +kernel)
    ·
      exact finish M base 10 hN [(1, 7), (7, 5)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw1 | exact hw7) [7, 2, 1, 1, 0, 6, 0, 5, 0, 0] 0 3 [0, 7, 5, 6] [3, 1, 2] (by decide +kernel)
    ·
      exact finish M base 10 hN [(1, 7), (7, 6)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw1 | exact hw7) [7, 2, 1, 1, 0, 0, 0, 6, 0, 0] 0 3 [0, 7, 6] [3, 1, 2] (by decide +kernel)
    · exact (hb7.2 rfl).elim
    ·
      exact finish M base 10 hN [(1, 7), (7, 8)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw1 | exact hw7) [7, 2, 1, 1, 0, 0, 0, 8, 7, 0] 0 3 [0, 7, 8] [3, 1, 2] (by decide +kernel)
    ·
      exact finish M base 10 hN [(1, 7), (7, 9)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw1 | exact hw7) [7, 2, 1, 1, 0, 0, 0, 9, 0, 7] 0 3 [0, 7, 9] [3, 1, 2] (by decide +kernel)
  ·
    exact finish M base 10 hN [(1, 8)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw1) [1, 8, 3, 5, 0, 2, 0, 0, 9, 1] 0 3 [0, 1, 8, 9] [3, 5, 2] (by decide +kernel)
  ·
    exact finish M base 10 hN [(1, 9)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw1) [1, 9, 3, 5, 0, 2, 0, 0, 0, 1] 0 3 [0, 1, 9] [3, 5, 2] (by decide +kernel)
