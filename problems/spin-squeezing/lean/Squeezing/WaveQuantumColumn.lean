module

public import Squeezing.WaveQuantumBlocks

@[expose] public section

/-!
# Removing the vacuum block on low input columns
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

omit [NormedSpace ℂ E] in
theorem mass_pred (l : ℕ) (v : ℕ → E) :
    ∑ i ∈ range l, ‖v (i-1)‖^2 ≤ 2*mass l v^2 := by
  cases l with
  | zero => simp [mass_empty]
  | succ l =>
    rw [sum_range_succ',Nat.zero_sub,mass_sq,two_mul]
    simp only [Nat.add_sub_cancel]
    apply add_le_add
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ l)) (fun _ _ _ => sq_nonneg _)
    exact single_le_sum (f:=fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _)
      (mem_range.mpr (Nat.succ_pos _))

theorem Variation.entry (h : Variation l D A)
    (hz : ∀ w : E, A (source 0 w) 0 = 0) {k : ℕ} (hk : k < l) (w : E) (i : ℕ) :
    ‖A (source k w) i‖^2 ≤
      2*(k+1:ℝ)*(‖bracket down A (source k w) (i-1)‖^2 +
        ‖bracket up A (source (k-1) w) i‖^2) +
      if i = k then 4*(k+1:ℝ)*(D*‖w‖)^2 else 0 := by
  split
  next ht =>
    subst i
    apply le_add_of_nonneg_of_le (by positivity)
    apply (pow_le_pow_left₀ (norm_nonneg _) (h.diagonal hz hk w) 2).trans
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [sq_nonneg (D*‖w‖)]
  next ht =>
    rw [add_zero]
    exact off_diagonal ht (block_identity A i k w)

theorem Variation.column (h : Variation l D A)
    (hz : ∀ w : E, A (source 0 w) 0 = 0) {k : ℕ} (hk : k < l) (w : E) :
    mass l (A (source k w)) ≤ 4*Real.sqrt (k+1)*(D*‖w‖) := by
  have hd := h.positive
  rw [←sq_le_sq₀ (mass_nonneg _ _) (by positivity),mass_sq]
  apply (sum_le_sum (fun i _ => h.entry hz hk w i)).trans
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr hk),
    ←mass_sq l (bracket up A (source (k-1) w)),mul_pow (4*Real.sqrt (k+1)),mul_pow 4,
    Real.sq_sqrt (by positivity)]
  have hy := (mass_pred l (bracket down A (source k w))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg _ _) (h.control false k hk w) 2)
      (by norm_num))
  have hz' := pow_le_pow_left₀ (mass_nonneg _ _) (h.control true (k-1) (by omega) w) 2
  change mass l (bracket up A (source (k-1) w))^2 ≤ _ at hz'
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hy hz')
    (by positivity : 0 ≤ 2*(k+1:ℝ))) _).trans
  nlinarith only [mul_nonneg (show 0 ≤ (k+1:ℝ) by positivity) (sq_nonneg (D*‖w‖))]

omit [NormedSpace ℂ E] in
theorem mass_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → E) (l : ℕ) :
    mass l (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (mass_add _ _ _).trans (add_le_add_right ih _)

omit [NormedSpace ℂ E] in
theorem sum_columns (r : ℕ) (v : ℕ → E) :
    ∑ i ∈ range r, ‖v i‖ ≤ Real.sqrt r*mass r v := by
  have hh := sum_mul_sq_le_sq_mul_sq (range r) (fun _ => (1:ℝ)) (fun i => ‖v i‖)
  rw [←sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (mass_nonneg _ _)),
    mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mass_sq]
  simpa using hh

theorem Variation.columns (h : Variation l D A) (hr : r ≤ l) (v : ℕ → E) :
    mass l (center A (trim r v)) ≤ 4*r*D*mass r v := by
  have hd := h.positive
  rw [trim_expand,map_sum]
  apply (mass_sum _ _ _).trans
  calc
    _ ≤ ∑ i ∈ range r, 4*Real.sqrt r*(D*‖v i‖) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      apply (h.centered.column (center_zero A) (hi'.trans_le hr) (v i)).trans
      have hx : (i:ℝ)+1 ≤ r := by exact_mod_cast hi'
      gcongr
    _ ≤ 4*Real.sqrt r*(D*(Real.sqrt r*mass r v)) := by
      rw [←mul_sum,←mul_sum]
      gcongr
      exact sum_columns _ _
    _ = _ := by
      rw [show 4*Real.sqrt r*(D*(Real.sqrt r*mass r v)) =
        4*(Real.sqrt r)^2*D*mass r v by ring,Real.sq_sqrt (Nat.cast_nonneg _)]

end Squeezing.WaveQuantum
