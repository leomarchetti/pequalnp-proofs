import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29038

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

def base : List (List ℕ) := [[1, 4], [3, 4, 5], [1, 3, 7], [0, 5], [2, 5], [6, 9], [0, 2, 8], [0, 1], [0, 2, 4, 9], [2, 6]]

end PEqualNP.Outside.L_lib_29038

open PEqualNP.Outside.L_lib_29038

theorem PEqualNP.Outside.L_lib_29038 : (let N : List (List ℕ) := [[1, 4], [3, 4, 5], [1, 3, 7], [0, 5], [2, 5], [6, 9], [0, 2, 8], [0, 1], [0, 2, 4, 9], [2, 6]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 10 → ∀ w ∈ base.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  obtain ⟨w0, hw0, hn0⟩ := extra_arc (M.getD 0 []) [1, 4] (by decide) (hM 0 (by decide)).2.2
  have hb0 := (hM 0 (by decide)).2.1 w0 hw0
  have hc0 : w0 = 0 ∨ w0 = 1 ∨ w0 = 2 ∨ w0 = 3 ∨ w0 = 4 ∨ w0 = 5 ∨ w0 = 6 ∨ w0 = 7 ∨ w0 = 8 ∨ w0 = 9 := by omega
  rcases hc0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hb0.2 rfl).elim
  · exact (hn0 (by decide)).elim
  ·
    obtain ⟨w3, hw3, hn3⟩ := extra_arc (M.getD 3 []) [0, 5] (by decide) (hM 3 (by decide)).2.2
    have hb3 := (hM 3 (by decide)).2.1 w3 hw3
    have hc3 : w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 3 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 := by omega
    rcases hc3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hn3 (by decide)).elim
    ·
      exact finish M base 10 hN [(0, 2), (3, 1)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw0 | exact hw3) [4, 3, 1, 1, 5, 6, 0, 0, 0, 0] 0 2 [0, 4, 5, 6] [2, 1, 3] (by decide +kernel)
    ·
      exact finish M base 10 hN [(0, 2), (3, 2)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw0 | exact hw3) [1, 5, 3, 2, 0, 6, 0, 0, 0, 0] 0 2 [0, 1, 5, 6] [2, 3] (by decide +kernel)
    · exact (hb3.2 rfl).elim
    ·
      exact finish M base 10 hN [(0, 2), (3, 4)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw0 | exact hw3) [1, 5, 3, 4, 2, 6, 0, 0, 0, 0] 0 2 [0, 1, 5, 6] [2, 3, 4] (by decide +kernel)
    · exact (hn3 (by decide)).elim
    ·
      obtain ⟨w4, hw4, hn4⟩ := extra_arc (M.getD 4 []) [2, 5] (by decide) (hM 4 (by decide)).2.2
      have hb4 := (hM 4 (by decide)).2.1 w4 hw4
      have hc4 : w4 = 0 ∨ w4 = 1 ∨ w4 = 2 ∨ w4 = 3 ∨ w4 = 4 ∨ w4 = 5 ∨ w4 = 6 ∨ w4 = 7 ∨ w4 = 8 ∨ w4 = 9 := by omega
      rcases hc4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        exact finish M base 10 hN [(0, 2), (3, 6), (4, 0)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4) [4, 0, 3, 6, 0, 0, 2, 0, 0, 0] 0 2 [0, 4] [2, 3, 6] (by decide +kernel)
      ·
        exact finish M base 10 hN [(0, 2), (3, 6), (4, 1)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4) [1, 4, 3, 6, 1, 0, 2, 0, 0, 0] 0 2 [0, 1, 4] [2, 3, 6] (by decide +kernel)
      · exact (hn4 (by decide)).elim
      ·
        exact finish M base 10 hN [(0, 2), (3, 6), (4, 3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4) [4, 5, 1, 0, 3, 6, 2, 0, 0, 0] 0 2 [0, 4, 3] [2, 1, 5, 6] (by decide +kernel)
      · exact (hb4.2 rfl).elim
      · exact (hn4 (by decide)).elim
      ·
        exact finish M base 10 hN [(0, 2), (3, 6), (4, 6)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4) [4, 5, 1, 0, 6, 9, 0, 0, 0, 2] 0 2 [0, 4, 6] [2, 1, 5, 9] (by decide +kernel)
      ·
        exact finish M base 10 hN [(0, 2), (3, 6), (4, 7)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4) [4, 0, 3, 6, 7, 0, 2, 0, 0, 0] 0 2 [0, 4, 7] [2, 3, 6] (by decide +kernel)
      ·
        exact finish M base 10 hN [(0, 2), (3, 6), (4, 8)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4) [4, 0, 3, 6, 8, 0, 2, 0, 0, 0] 0 2 [0, 4, 8] [2, 3, 6] (by decide +kernel)
      ·
        obtain ⟨w5, hw5, hn5⟩ := extra_arc (M.getD 5 []) [6, 9] (by decide) (hM 5 (by decide)).2.2
        have hb5 := (hM 5 (by decide)).2.1 w5 hw5
        have hc5 : w5 = 0 ∨ w5 = 1 ∨ w5 = 2 ∨ w5 = 3 ∨ w5 = 4 ∨ w5 = 5 ∨ w5 = 6 ∨ w5 = 7 ∨ w5 = 8 ∨ w5 = 9 := by omega
        rcases hc5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          exact finish M base 10 hN [(0, 2), (3, 6), (4, 9), (5, 0)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4 | exact hw5) [1, 5, 3, 6, 0, 0, 2, 0, 0, 0] 0 2 [0, 1, 5] [2, 3, 6] (by decide +kernel)
        ·
          exact finish M base 10 hN [(0, 2), (3, 6), (4, 9), (5, 1)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4 | exact hw5) [1, 5, 3, 6, 0, 1, 2, 0, 0, 0] 0 2 [0, 1, 5] [2, 3, 6] (by decide +kernel)
        ·
          exact finish M base 10 hN [(0, 2), (3, 6), (4, 9), (5, 2)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4 | exact hw5) [4, 5, 1, 0, 9, 2, 0, 0, 0, 6] 0 2 [0, 4, 9, 6] [2, 1, 5] (by decide +kernel)
        ·
          exact finish M base 10 hN [(0, 2), (3, 6), (4, 9), (5, 3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4 | exact hw5) [4, 0, 3, 5, 9, 3, 0, 0, 0, 6] 0 2 [0, 4, 9, 6] [2, 3, 5] (by decide +kernel)
        ·
          exact finish M base 10 hN [(0, 2), (3, 6), (4, 9), (5, 4)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4 | exact hw5) [4, 0, 3, 6, 5, 4, 2, 0, 0, 0] 0 2 [0, 4, 5] [2, 3, 6] (by decide +kernel)
        · exact (hb5.2 rfl).elim
        · exact (hn5 (by decide)).elim
        ·
          exact finish M base 10 hN [(0, 2), (3, 6), (4, 9), (5, 7)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4 | exact hw5) [1, 5, 3, 6, 0, 7, 2, 0, 0, 0] 0 2 [0, 1, 5, 7] [2, 3, 6] (by decide +kernel)
        ·
          exact finish M base 10 hN [(0, 2), (3, 6), (4, 9), (5, 8)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> first | exact hw0 | exact hw3 | exact hw4 | exact hw5) [1, 5, 3, 6, 0, 8, 2, 0, 0, 0] 0 2 [0, 1, 5, 8] [2, 3, 6] (by decide +kernel)
        · exact (hn5 (by decide)).elim
    ·
      exact finish M base 10 hN [(0, 2), (3, 7)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw0 | exact hw3) [4, 3, 1, 7, 5, 6, 0, 1, 0, 0] 0 2 [0, 4, 5, 6] [2, 1, 3, 7] (by decide +kernel)
    ·
      exact finish M base 10 hN [(0, 2), (3, 8)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw0 | exact hw3) [1, 5, 3, 8, 0, 6, 0, 0, 2, 0] 0 2 [0, 1, 5, 6] [2, 3, 8] (by decide +kernel)
    ·
      exact finish M base 10 hN [(0, 2), (3, 9)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> first | exact hw0 | exact hw3) [1, 5, 3, 9, 0, 6, 0, 0, 0, 2] 0 2 [0, 1, 5, 6] [2, 3, 9] (by decide +kernel)
  ·
    exact finish M base 10 hN [(0, 3)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw0) [3, 4, 1, 0, 2, 0, 0, 0, 0, 0] 0 2 [0, 3] [2, 1, 4] (by decide +kernel)
  · exact (hn0 (by decide)).elim
  ·
    exact finish M base 10 hN [(0, 5)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw0) [5, 4, 1, 0, 2, 6, 0, 0, 0, 0] 0 2 [0, 5, 6] [2, 1, 4] (by decide +kernel)
  ·
    exact finish M base 10 hN [(0, 6)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw0) [6, 4, 1, 0, 2, 0, 0, 0, 0, 0] 0 2 [0, 6] [2, 1, 4] (by decide +kernel)
  ·
    exact finish M base 10 hN [(0, 7)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw0) [7, 4, 1, 0, 2, 0, 0, 0, 0, 0] 0 2 [0, 7] [2, 1, 4] (by decide +kernel)
  ·
    exact finish M base 10 hN [(0, 8)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw0) [8, 4, 1, 0, 2, 0, 0, 0, 0, 0] 0 2 [0, 8] [2, 1, 4] (by decide +kernel)
  ·
    exact finish M base 10 hN [(0, 9)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl <;> first | exact hw0) [9, 4, 1, 0, 2, 0, 0, 0, 0, 6] 0 2 [0, 9, 6] [2, 1, 4] (by decide +kernel)
