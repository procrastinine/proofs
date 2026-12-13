import Kpz.Profile.ScatterFluctuation
import Kpz.Profile.ScatterExteriorRegister

/-!
# Exact fluctuations in the product of rectangular modules

At normalized trace the charges of different registers are orthogonal.
Consequently the covariance on a list of independent rows is the sum of
their individual trace forms, with no restriction on the rapidities.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Rows.Gate

namespace Kpz.Profile.Scatter

variable {α : Type} [Fintype α] [DecidableEq α]

section Registers

variable (I : α → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]

lemma tauA_local (i : α) (A : Matrix (I i) (I i) ℂ) :
    tauA (localFactor I i A) = tauA A := by
  rw [localFactor_tensor, tauA_tensorMatrix, Fintype.prod_eq_single i, Function.update_self]
  intro j hj
  rw [Function.update_of_ne hj, tauA_one]

lemma tauA_independent {i j : α} (hij : i ≠ j)
    {A : Matrix (I i) (I i) ℂ} (ha : tauA A = 0) (B : Matrix (I j) (I j) ℂ) :
    tauA (localFactor I i A * localFactor I j B) = 0 := by
  rw [localFactor_tensor, localFactor_tensor, tensorMatrix_mul, tauA_tensorMatrix]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Function.update_self, Function.update_of_ne hij, Matrix.mul_one, ha]

lemma tauA_local_sum (i : α) {A : Matrix (I i) (I i) ℂ} (ha : tauA A = 0)
    (B : ∀ i, Matrix (I i) (I i) ℂ) {L : List α} (hl : L.Nodup) :
    tauA (localFactor I i A * (L.map fun j => localFactor I j (B j)).sum) =
      if i ∈ L then tauA (A * B i) else 0 := by
  induction L with
  | nil => simp [tauA]
  | cons j L ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.sum_cons, Matrix.mul_add, tauA_add, ih ht]
    by_cases e : i = j
    · subst j
      rw [← map_mul, tauA_local, ite_eq_right hj, add_zero, ite_eq_left (List.mem_cons_self ..)]
    rw [tauA_independent I e ha, zero_add]
    simp [e]

lemma tauA_sum_pair (A B : ∀ i, Matrix (I i) (I i) ℂ) (hA : ∀ i, tauA (A i) = 0)
    (L : List α) {M : List α} (hm : M.Nodup) :
    tauA ((L.map fun i => localFactor I i (A i)).sum *
      (M.map fun j => localFactor I j (B j)).sum) =
      (L.map fun i => if i ∈ M then tauA (A i * B i) else 0).sum := by
  induction L with
  | nil => simp [tauA]
  | cons i L ih =>
    rw [List.map_cons, List.sum_cons, Matrix.add_mul, tauA_add, ih,
      tauA_local_sum I i (hA i) B hm, List.map_cons, List.sum_cons]

end Registers

variable {d : ℕ} [NeZero d] {a : α → ℕ} (ha : ∀ i, a i ≤ d)
  (s : α → RowLabel) (N : ℝ) {q p : Matrix (Fin d) (Fin d) ℂ}

lemma exteriorCharge_traceless (ht : trace q = 0) (L : List α) :
    tauA (exteriorCharge ha s N q L) = 0 := by
  induction L with
  | nil => simp [exteriorCharge, tauA]
  | cons i L ih =>
    unfold exteriorCharge at ih ⊢
    rw [List.map_cons, List.sum_cons, tauA_add, ih, add_zero, tauA_local]
    exact ntr_eq_zero_of_trace _ (RectangleModule.trace_action_zero _ (ha i) ht)

lemma exteriorCharge_pair (hd : 2 ≤ d) (ht : trace q = 0) (hp : trace p = 0)
    (L : List α) {M : List α} (hm : M.Nodup) :
    tauA (exteriorCharge ha s N q L * exteriorCharge ha s N p M) =
      (L.map fun i => if i ∈ M then
        (RectangleModule.traceFactor d (a i) (width N (s i)) : ℂ) * trace (q * p) else 0).sum := by
  let R (i : α) := exteriorRectangle (ha i) (width N (s i))
  have h : ∀ i, tauA ((R i).action q) = 0 :=
    fun i => ntr_eq_zero_of_trace _ ((R i).trace_action_zero (ha i) ht)
  rw [exteriorCharge, exteriorCharge,
    tauA_sum_pair (ExteriorSite ha s N) (fun i => (R i).action q) (fun i => (R i).action p) h L hm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  split_ifs
  · exact (R i).ntr_action (ha i) hd hp q
  rfl

theorem exteriorCharge_square (hd : 2 ≤ d) (ht : trace q = 0)
    {L : List α} (hl : L.Nodup) :
    tauA (exteriorCharge ha s N q L * exteriorCharge ha s N q L) =
      (L.map fun i => (RectangleModule.traceFactor d (a i) (width N (s i)) : ℂ) *
        trace (q * q)).sum := by
  rw [exteriorCharge_pair ha s N hd ht ht L hl]
  exact congrArg List.sum (List.map_congr_left fun _ hi => ite_eq_left hi)

end Kpz.Profile.Scatter
