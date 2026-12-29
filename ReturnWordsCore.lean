/-
  ReturnWordsCore.lean
  Standalone zero-import Lean 4.37.1 formalization of the trim closure on
  return words, monotonicity, idempotence, reversal symmetry, the universal
  odd-length obstruction (epsilon not in Trim^inf(W)), and exact finite
  witnesses from arXiv:2612.45330v1 (Jason Cheng, William Nguyen, and
  Tom Stoiber, "Trimming Return Words of Irrational Rotations", Dec 28, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace ReturnWordsCore

/-! ## Section 1: Trim closure `Trim^inf(W)` -/

/-- The trim closure of a set of words `W : List α → Prop`:
    closed under deleting a prefix in the closure plus one adjacent letter,
    or deleting a suffix in the closure plus one adjacent letter. -/
inductive InTrimClosure {α : Type} (W : List α → Prop) : List α → Prop
  | base (w : List α) : W w → InTrimClosure W w
  | trimPrefix (p w : List α) (a : α) :
      InTrimClosure W (p ++ a :: w) →
      InTrimClosure W p →
      InTrimClosure W w
  | trimSuffix (w s : List α) (a : α) :
      InTrimClosure W (w ++ a :: s) →
      InTrimClosure W s →
      InTrimClosure W w

/-- Monotonicity: if `W ⊆ W'`, then `Trim^inf(W) ⊆ Trim^inf(W')`. -/
theorem trimClosure_mono {α : Type} (W W' : List α → Prop)
    (hsub : ∀ u, W u → W' u) (w : List α)
    (hw : InTrimClosure W w) : InTrimClosure W' w := by
  induction hw with
  | base u hu => exact InTrimClosure.base u (hsub u hu)
  | trimPrefix p u a _ _ ih1 ih2 => exact InTrimClosure.trimPrefix p u a ih1 ih2
  | trimSuffix u s a _ _ ih1 ih2 => exact InTrimClosure.trimSuffix u s a ih1 ih2

/-- Idempotence: `Trim^inf(Trim^inf(W)) = Trim^inf(W)`. -/
theorem trimClosure_idem {α : Type} (W : List α → Prop) (w : List α) :
    InTrimClosure (InTrimClosure W) w ↔ InTrimClosure W w := by
  constructor
  · intro hw
    induction hw with
    | base u hu => exact hu
    | trimPrefix p u a _ _ ih1 ih2 => exact InTrimClosure.trimPrefix p u a ih1 ih2
    | trimSuffix u s a _ _ ih1 ih2 => exact InTrimClosure.trimSuffix u s a ih1 ih2
  · intro hw
    exact InTrimClosure.base w hw

/-! ## Section 2: Reversal symmetry -/

/-- Set of reversed words. -/
def revSet {α : Type} (W : List α → Prop) (w : List α) : Prop :=
  W w.reverse

/-- Helper: reversing preserves membership in `InTrimClosure`. -/
private theorem trimClosure_reverse_mp {α : Type} (W : List α → Prop) (w : List α)
    (hw : InTrimClosure W w) : InTrimClosure (revSet W) w.reverse := by
  induction hw with
  | base u hu =>
    apply InTrimClosure.base
    unfold revSet
    simpa only [List.reverse_reverse] using hu
  | trimPrefix p u a _ _ ih1 ih2 =>
    have hrev : (p ++ a :: u).reverse = u.reverse ++ a :: p.reverse := by
      simp [List.reverse_append, List.reverse_cons, List.append_assoc]
    rw [hrev] at ih1
    exact InTrimClosure.trimSuffix u.reverse p.reverse a ih1 ih2
  | trimSuffix u s a _ _ ih1 ih2 =>
    have hrev : (u ++ a :: s).reverse = s.reverse ++ a :: u.reverse := by
      simp [List.reverse_append, List.reverse_cons, List.append_assoc]
    rw [hrev] at ih1
    exact InTrimClosure.trimPrefix s.reverse u.reverse a ih1 ih2

/-- Reversal symmetry: `w ∈ Trim^inf(W) ↔ w.reverse ∈ Trim^inf(revSet W)`. -/
theorem trimClosure_reverse_iff {α : Type} (W : List α → Prop) (w : List α) :
    InTrimClosure W w ↔ InTrimClosure (revSet W) w.reverse := by
  constructor
  · exact trimClosure_reverse_mp W w
  · intro h
    have h2 := trimClosure_reverse_mp (revSet W) w.reverse h
    have heq : revSet (revSet W) = W := by
      funext u
      simp [revSet]
    rw [heq, List.reverse_reverse] at h2
    exact h2

/-! ## Section 3: Universal odd-length obstruction (`epsilon ∉ Trim^inf(W)`) -/

/-- Odd-length invariance: if every word in `W` has odd length, then EVERY word
    in `Trim^inf(W)` has odd length (for ANY alphabet `α`, ANY word set `W`). -/
theorem trimClosure_all_odd {α : Type} (W : List α → Prop)
    (hodd : ∀ u, W u → u.length % 2 = 1) (w : List α)
    (hw : InTrimClosure W w) : w.length % 2 = 1 := by
  induction hw with
  | base u hu => exact hodd u hu
  | trimPrefix p u a _ _ ih1 ih2 =>
    simp only [List.length_append, List.length_cons] at ih1
    omega
  | trimSuffix u s a _ _ ih1 ih2 =>
    simp only [List.length_append, List.length_cons] at ih1
    omega

/-- Corollary: if every word in `W` has odd length, then the empty word `[]`
    does NOT lie in `Trim^inf(W)`. -/
theorem empty_not_in_trimClosure_of_all_odd {α : Type} (W : List α → Prop)
    (hodd : ∀ u, W u → u.length % 2 = 1) :
    ¬ InTrimClosure W [] := by
  intro h
  have := trimClosure_all_odd W hodd [] h
  simp at this

/-! ## Section 4: Positive and negative finite witnesses -/

/-- Any two words `[a]` and `[a, b]` (with `a, b : α`) put `[]` into `Trim^inf(W)` in 1 step. -/
theorem empty_in_trimClosure_pair_1_2 {α : Type} (a b : α) :
    InTrimClosure (fun w => w = [a] ∨ w = [a, b]) [] := by
  have h1 : InTrimClosure (fun w => w = [a] ∨ w = [a, b]) [a] :=
    InTrimClosure.base [a] (Or.inl rfl)
  have h2 : InTrimClosure (fun w => w = [a] ∨ w = [a, b]) [a, b] :=
    InTrimClosure.base [a, b] (Or.inr rfl)
  exact InTrimClosure.trimPrefix [a] [] b h2 h1

/-- Multi-step witness: `{[0, 0], [0, 0, 1, 0]}` generates `[]` in 2 trim steps:
    trim `[0, 0]` + `1` from `[0, 0, 1, 0]` -> `[0]`, then trim `[0]` + `0` from `[0, 0]` -> `[]`. -/
theorem empty_in_trimClosure_two_step :
    let W : List Nat → Prop := fun w => w = [0, 0] ∨ w = [0, 0, 1, 0]
    InTrimClosure W [] := by
  intro W
  have h00 : InTrimClosure W [0, 0] := InTrimClosure.base [0, 0] (Or.inl rfl)
  have h0010 : InTrimClosure W [0, 0, 1, 0] := InTrimClosure.base [0, 0, 1, 0] (Or.inr rfl)
  have h0 : InTrimClosure W [0] := InTrimClosure.trimPrefix [0, 0] [0] 1 h0010 h00
  exact InTrimClosure.trimPrefix [0] [] 0 h00 h0

/-- Negative witness: `[] ∉ Trim^inf({[0], [0, 1, 0]})` since all base words have odd length. -/
theorem empty_not_in_trimClosure_odd_pair :
    ¬ InTrimClosure (fun w : List Nat => w = [0] ∨ w = [0, 1, 0]) [] := by
  apply empty_not_in_trimClosure_of_all_odd
  rintro u (rfl | rfl) <;> decide

end ReturnWordsCore
