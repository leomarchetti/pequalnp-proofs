import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30145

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

theorem cons_ok {M : List (List ℕ)} {v w : ℕ} {E : List (ℕ × ℕ)} (h : w ∈ M.getD v [])
    (hE : ∀ e ∈ E, e.2 ∈ M.getD e.1 []) : ∀ e ∈ (v, w) :: E, e.2 ∈ M.getD e.1 [] := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact hE e he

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

def base : List (List ℕ) := [[5, 7], [2, 10], [3, 4], [4, 6], [0, 6], [1, 2], [0, 11], [5, 9], [1, 5], [1, 8], [2, 3], [0, 12], [0, 5]]

end PEqualNP.Outside.L_lib_30145

open PEqualNP.Outside.L_lib_30145

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_30145 : (let N : List (List ℕ) := [[5, 7], [2, 10], [3, 4], [4, 6], [0, 6], [1, 2], [0, 11], [5, 9], [1, 5], [1, 8], [2, 3], [0, 12], [0, 5]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro M hlen hM
  have hN : ∀ v, v < 13 → ∀ w ∈ base.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
  have hE : ∀ e ∈ ([] : List (ℕ × ℕ)), e.2 ∈ M.getD e.1 [] := by simp
  obtain ⟨w3, hw3, hn3⟩ := extra_arc _ [4, 6] (by decide) (hM 3 (by decide)).2.2
  have hb3 := (hM 3 (by decide)).2.1 w3 hw3
  have hc3 : w3 = 0 ∨ w3 = 1 ∨ w3 = 2 ∨ w3 = 3 ∨ w3 = 4 ∨ w3 = 5 ∨ w3 = 6 ∨ w3 = 7 ∨ w3 = 8 ∨ w3 = 9 ∨ w3 = 10 ∨ w3 = 11 ∨ w3 = 12 := by omega
  rcases hc3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hE := cons_ok hw3 hE
    exact finish M base 13 hN _ hE [7, 10, 4, 0, 6, 2, 11, 9, 0, 1, 3, 12, 5] 5 9 [5, 2, 4, 6, 11, 12] [9, 1, 10, 3, 0, 7] (by decide +kernel)
  · have hE := cons_ok hw3 hE
    exact finish M base 13 hN _ hE [5, 10, 4, 1, 0, 2, 0, 0, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3] (by decide +kernel)
  · have hE := cons_ok hw3 hE
    obtain ⟨w8, hw8, hn8⟩ := extra_arc _ [1, 5] (by decide) (hM 8 (by decide)).2.2
    have hb8 := (hM 8 (by decide)).2.1 w8 hw8
    have hc8 : w8 = 0 ∨ w8 = 1 ∨ w8 = 2 ∨ w8 = 3 ∨ w8 = 4 ∨ w8 = 5 ∨ w8 = 6 ∨ w8 = 7 ∨ w8 = 8 ∨ w8 = 9 ∨ w8 = 10 ∨ w8 = 11 ∨ w8 = 12 := by omega
    rcases hc8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 0, 3, 2, 0, 2, 0, 9, 0, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 0, 7] (by decide +kernel)
    · exact (hn8 (by decide)).elim
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 10, 4, 6, 0, 1, 11, 9, 2, 8, 3, 12, 5] 5 9 [5, 1, 10, 3, 6, 11, 12] [9, 8, 2, 4, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      obtain ⟨w10, hw10, hn10⟩ := extra_arc _ [2, 3] (by decide) (hM 10 (by decide)).2.2
      have hb10 := (hM 10 (by decide)).2.1 w10 hw10
      have hc10 : w10 = 0 ∨ w10 = 1 ∨ w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 ∨ w10 = 10 ∨ w10 = 11 ∨ w10 = 12 := by omega
      rcases hc10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 3, 2, 0, 2, 0, 9, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [0, 10, 3, 2, 0, 1, 0, 0, 3, 8, 1, 0, 0] 5 9 [5, 1, 10] [9, 8, 3, 2] (by decide +kernel)
      · exact (hn10 (by decide)).elim
      · exact (hn10 (by decide)).elim
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 3, 2, 0, 2, 0, 9, 0, 1, 4, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 4, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [0, 10, 3, 2, 0, 1, 0, 0, 3, 8, 5, 0, 0] 5 9 [5, 1, 10] [9, 8, 3, 2] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 3, 2, 0, 2, 0, 9, 0, 1, 6, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 6, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [0, 10, 3, 2, 0, 2, 0, 9, 0, 1, 7, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [0, 10, 3, 2, 0, 2, 0, 0, 1, 1, 8, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 8] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [0, 10, 3, 2, 0, 2, 0, 0, 0, 1, 9, 0, 0] 5 9 [5, 2, 3] [9, 1, 10] (by decide +kernel)
      · exact (hb10.2 rfl).elim
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 3, 2, 0, 2, 0, 9, 0, 1, 11, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 11, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 3, 2, 0, 2, 0, 9, 0, 1, 12, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 12, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 0, 3, 2, 0, 2, 0, 9, 4, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 4, 0, 7] (by decide +kernel)
    · exact (hn8 (by decide)).elim
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 0, 3, 2, 0, 2, 0, 9, 6, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 6, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [0, 0, 3, 2, 0, 2, 0, 9, 7, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 7] (by decide +kernel)
    · exact (hb8.2 rfl).elim
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [0, 0, 3, 2, 0, 2, 0, 0, 9, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      obtain ⟨w1, hw1, hn1⟩ := extra_arc _ [2, 10] (by decide) (hM 1 (by decide)).2.2
      have hb1 := (hM 1 (by decide)).2.1 w1 hw1
      have hc1 : w1 = 0 ∨ w1 = 1 ∨ w1 = 2 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 7 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 ∨ w1 = 11 ∨ w1 = 12 := by omega
      rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [5, 0, 3, 2, 0, 1, 0, 0, 10, 8, 2, 0, 0] 5 9 [5, 1, 0] [9, 8, 10, 2, 3] (by decide +kernel)
      · exact (hb1.2 rfl).elim
      · exact (hn1 (by decide)).elim
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 3, 4, 6, 0, 1, 11, 9, 10, 8, 2, 12, 5] 5 9 [5, 1, 3, 6, 11, 12] [9, 8, 10, 2, 4, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 4, 3, 2, 0, 2, 0, 9, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 4, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [0, 5, 3, 2, 0, 1, 0, 0, 10, 8, 2, 0, 0] 5 9 [5, 1] [9, 8, 10, 2, 3] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 6, 3, 2, 0, 2, 0, 9, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 6, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [0, 7, 3, 2, 0, 1, 0, 5, 10, 8, 2, 0, 0] 5 9 [5, 1, 7] [9, 8, 10, 2, 3] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [0, 8, 3, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 8] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [0, 9, 3, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1] (by decide +kernel)
      · exact (hn1 (by decide)).elim
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 11, 3, 2, 0, 2, 0, 9, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 11, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [0, 12, 3, 2, 0, 1, 0, 0, 10, 8, 2, 0, 5] 5 9 [5, 1, 12] [9, 8, 10, 2, 3] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 0, 3, 2, 0, 2, 0, 9, 11, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 11, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 0, 3, 2, 0, 2, 0, 9, 12, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 12, 0, 7] (by decide +kernel)
  · exact (hb3.2 rfl).elim
  · exact (hn3 (by decide)).elim
  · have hE := cons_ok hw3 hE
    obtain ⟨w8, hw8, hn8⟩ := extra_arc _ [1, 5] (by decide) (hM 8 (by decide)).2.2
    have hb8 := (hM 8 (by decide)).2.1 w8 hw8
    have hc8 : w8 = 0 ∨ w8 = 1 ∨ w8 = 2 ∨ w8 = 3 ∨ w8 = 4 ∨ w8 = 5 ∨ w8 = 6 ∨ w8 = 7 ∨ w8 = 8 ∨ w8 = 9 ∨ w8 = 10 ∨ w8 = 11 ∨ w8 = 12 := by omega
    rcases hc8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 0, 3, 5, 0, 2, 0, 9, 0, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 0, 7] (by decide +kernel)
    · exact (hn8 (by decide)).elim
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 10, 4, 5, 0, 1, 0, 9, 2, 8, 3, 0, 0] 5 9 [5, 1, 10, 3] [9, 8, 2, 4, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      obtain ⟨w10, hw10, hn10⟩ := extra_arc _ [2, 3] (by decide) (hM 10 (by decide)).2.2
      have hb10 := (hM 10 (by decide)).2.1 w10 hw10
      have hc10 : w10 = 0 ∨ w10 = 1 ∨ w10 = 2 ∨ w10 = 3 ∨ w10 = 4 ∨ w10 = 5 ∨ w10 = 6 ∨ w10 = 7 ∨ w10 = 8 ∨ w10 = 9 ∨ w10 = 10 ∨ w10 = 11 ∨ w10 = 12 := by omega
      rcases hc10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 3, 5, 0, 2, 0, 9, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 0, 4, 0, 1, 0, 9, 3, 8, 1, 0, 0] 5 9 [5, 1, 10] [9, 8, 3, 4, 0, 7] (by decide +kernel)
      · exact (hn10 (by decide)).elim
      · exact (hn10 (by decide)).elim
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 3, 5, 0, 2, 0, 9, 0, 1, 4, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 4, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 0, 4, 0, 1, 0, 9, 3, 8, 5, 0, 0] 5 9 [5, 1, 10] [9, 8, 3, 4, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 3, 5, 0, 2, 0, 9, 0, 1, 6, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 6, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [0, 10, 3, 5, 0, 2, 0, 9, 0, 1, 7, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [0, 10, 3, 5, 0, 2, 0, 0, 1, 1, 8, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 8] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [0, 10, 3, 5, 0, 2, 0, 0, 0, 1, 9, 0, 0] 5 9 [5, 2, 3] [9, 1, 10] (by decide +kernel)
      · exact (hb10.2 rfl).elim
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 3, 5, 0, 2, 0, 9, 0, 1, 11, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 11, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw10 hE
        exact finish M base 13 hN _ hE [7, 10, 3, 5, 0, 2, 0, 9, 0, 1, 12, 0, 0] 5 9 [5, 2, 3] [9, 1, 10, 12, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 0, 3, 5, 0, 2, 0, 9, 4, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 4, 0, 7] (by decide +kernel)
    · exact (hn8 (by decide)).elim
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 0, 3, 5, 0, 2, 0, 9, 6, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 6, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [0, 0, 3, 5, 0, 2, 0, 9, 7, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 7] (by decide +kernel)
    · exact (hb8.2 rfl).elim
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [0, 0, 3, 5, 0, 2, 0, 0, 9, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      obtain ⟨w1, hw1, hn1⟩ := extra_arc _ [2, 10] (by decide) (hM 1 (by decide)).2.2
      have hb1 := (hM 1 (by decide)).2.1 w1 hw1
      have hc1 : w1 = 0 ∨ w1 = 1 ∨ w1 = 2 ∨ w1 = 3 ∨ w1 = 4 ∨ w1 = 5 ∨ w1 = 6 ∨ w1 = 7 ∨ w1 = 8 ∨ w1 = 9 ∨ w1 = 10 ∨ w1 = 11 ∨ w1 = 12 := by omega
      rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 0, 3, 5, 0, 2, 0, 9, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 0, 7] (by decide +kernel)
      · exact (hb1.2 rfl).elim
      · exact (hn1 (by decide)).elim
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 3, 4, 5, 0, 1, 0, 9, 10, 8, 2, 0, 0] 5 9 [5, 1, 3] [9, 8, 10, 2, 4, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 4, 3, 5, 0, 2, 0, 9, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 4, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 5, 4, 0, 0, 1, 0, 9, 10, 8, 2, 0, 0] 5 9 [5, 1] [9, 8, 10, 2, 4, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 6, 3, 5, 0, 2, 0, 9, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 6, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [0, 7, 3, 5, 0, 2, 0, 9, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 7] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [0, 8, 3, 5, 0, 2, 0, 0, 1, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 8] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [0, 9, 3, 5, 0, 2, 0, 0, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1] (by decide +kernel)
      · exact (hn1 (by decide)).elim
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 11, 3, 5, 0, 2, 0, 9, 0, 1, 0, 0, 0] 5 9 [5, 2, 3] [9, 1, 11, 0, 7] (by decide +kernel)
      · have hE := cons_ok hw1 hE
        exact finish M base 13 hN _ hE [7, 12, 4, 0, 0, 1, 0, 9, 10, 8, 2, 0, 5] 5 9 [5, 1, 12] [9, 8, 10, 2, 4, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 0, 3, 5, 0, 2, 0, 9, 11, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 11, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw8 hE
      exact finish M base 13 hN _ hE [7, 0, 3, 5, 0, 2, 0, 9, 12, 8, 0, 0, 0] 5 9 [5, 2, 3] [9, 8, 12, 0, 7] (by decide +kernel)
  · exact (hn3 (by decide)).elim
  · have hE := cons_ok hw3 hE
    exact finish M base 13 hN _ hE [5, 10, 4, 7, 0, 2, 0, 9, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 7] (by decide +kernel)
  · have hE := cons_ok hw3 hE
    exact finish M base 13 hN _ hE [5, 10, 4, 8, 0, 2, 0, 0, 1, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 8] (by decide +kernel)
  · have hE := cons_ok hw3 hE
    exact finish M base 13 hN _ hE [5, 10, 4, 9, 0, 2, 0, 0, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3] (by decide +kernel)
  · have hE := cons_ok hw3 hE
    exact finish M base 13 hN _ hE [5, 10, 4, 10, 0, 2, 0, 0, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3] (by decide +kernel)
  · have hE := cons_ok hw3 hE
    obtain ⟨w6, hw6, hn6⟩ := extra_arc _ [0, 11] (by decide) (hM 6 (by decide)).2.2
    have hb6 := (hM 6 (by decide)).2.1 w6 hw6
    have hc6 : w6 = 0 ∨ w6 = 1 ∨ w6 = 2 ∨ w6 = 3 ∨ w6 = 4 ∨ w6 = 5 ∨ w6 = 6 ∨ w6 = 7 ∨ w6 = 8 ∨ w6 = 9 ∨ w6 = 10 ∨ w6 = 11 ∨ w6 = 12 := by omega
    rcases hc6 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hn6 (by decide)).elim
    · have hE := cons_ok hw6 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 1, 0, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6] (by decide +kernel)
    · have hE := cons_ok hw6 hE
      exact finish M base 13 hN _ hE [7, 10, 4, 11, 6, 2, 2, 9, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 6] [9, 1, 10, 3, 11, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw6 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 3, 0, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6] (by decide +kernel)
    · have hE := cons_ok hw6 hE
      exact finish M base 13 hN _ hE [7, 10, 4, 11, 6, 2, 4, 9, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 6] [9, 1, 10, 3, 11, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw6 hE
      exact finish M base 13 hN _ hE [7, 10, 4, 11, 6, 2, 5, 9, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 6] [9, 1, 10, 3, 11, 0, 7] (by decide +kernel)
    · exact (hb6.2 rfl).elim
    · have hE := cons_ok hw6 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 7, 9, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6, 7] (by decide +kernel)
    · have hE := cons_ok hw6 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 8, 0, 1, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6, 8] (by decide +kernel)
    · have hE := cons_ok hw6 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 9, 0, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6] (by decide +kernel)
    · have hE := cons_ok hw6 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 10, 0, 0, 1, 3, 0, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6] (by decide +kernel)
    · exact (hn6 (by decide)).elim
    · have hE := cons_ok hw6 hE
      exact finish M base 13 hN _ hE [7, 10, 4, 11, 6, 2, 12, 9, 0, 1, 3, 0, 5] 5 9 [5, 2, 4, 6, 12] [9, 1, 10, 3, 11, 0, 7] (by decide +kernel)
  · have hE := cons_ok hw3 hE
    obtain ⟨w11, hw11, hn11⟩ := extra_arc _ [0, 12] (by decide) (hM 11 (by decide)).2.2
    have hb11 := (hM 11 (by decide)).2.1 w11 hw11
    have hc11 : w11 = 0 ∨ w11 = 1 ∨ w11 = 2 ∨ w11 = 3 ∨ w11 = 4 ∨ w11 = 5 ∨ w11 = 6 ∨ w11 = 7 ∨ w11 = 8 ∨ w11 = 9 ∨ w11 = 10 ∨ w11 = 11 ∨ w11 = 12 := by omega
    rcases hc11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hn11 (by decide)).elim
    · have hE := cons_ok hw11 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 11, 0, 0, 1, 3, 1, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6, 11] (by decide +kernel)
    · have hE := cons_ok hw11 hE
      exact finish M base 13 hN _ hE [7, 10, 4, 12, 6, 2, 11, 9, 0, 1, 3, 2, 0] 5 9 [5, 2, 4, 6, 11] [9, 1, 10, 3, 12, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw11 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 11, 0, 0, 1, 3, 3, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6, 11] (by decide +kernel)
    · have hE := cons_ok hw11 hE
      exact finish M base 13 hN _ hE [7, 10, 4, 12, 6, 2, 11, 9, 0, 1, 3, 4, 0] 5 9 [5, 2, 4, 6, 11] [9, 1, 10, 3, 12, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw11 hE
      exact finish M base 13 hN _ hE [7, 10, 4, 12, 6, 2, 11, 9, 0, 1, 3, 5, 0] 5 9 [5, 2, 4, 6, 11] [9, 1, 10, 3, 12, 0, 7] (by decide +kernel)
    · have hE := cons_ok hw11 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 11, 0, 0, 1, 3, 6, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6, 11] (by decide +kernel)
    · have hE := cons_ok hw11 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 11, 9, 0, 1, 3, 7, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6, 11, 7] (by decide +kernel)
    · have hE := cons_ok hw11 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 11, 0, 1, 1, 3, 8, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6, 11, 8] (by decide +kernel)
    · have hE := cons_ok hw11 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 11, 0, 0, 1, 3, 9, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6, 11] (by decide +kernel)
    · have hE := cons_ok hw11 hE
      exact finish M base 13 hN _ hE [5, 10, 4, 6, 0, 2, 11, 0, 0, 1, 3, 10, 0] 5 9 [5, 2, 4, 0] [9, 1, 10, 3, 6, 11] (by decide +kernel)
    · exact (hb11.2 rfl).elim
    · exact (hn11 (by decide)).elim
