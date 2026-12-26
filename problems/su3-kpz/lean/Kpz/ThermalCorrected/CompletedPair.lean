import Kpz.ThermalCorrected.LeftLimit

/-!
# End correlations after completing the final site

A term on the last site may change the state there by order one.
For a centred spin far to its left the change of the two-point
function is still exponentially small, uniformly in the position
of the second spin.
-/

noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalState

open Kpz.ThermalTransport.FiniteRow Kpz.ThermalTransport.Auxiliary Kpz.Singlet
variable {d n a b r : ℕ} [NeZero d] {η : Bond d} {p q : One d} {β ρ : ℝ}
    {A B : Obs d (n+1)}

lemma left_average_decay (L : Buffer (correctionBound η (β/2)))
    (ha : Before a A) (hz : gibbs (η.HZ 0 (n+1)) β A = 0)
    (hb : After b B) (he : b ≤ n) (hs : a+2*r+1 ≤ b) :
    ‖gibbs (η.HZ 0 (n+1)) β (A*B)‖ ≤ L.coeff*‖A‖*‖B‖*L.q⁻¹^r := by
  have h := finite_decay η univ L le_rfl ha hb (by omega) (t:=r) (Or.inr hs)
  rw [← HZ_all,connected,hz,zero_mul,sub_zero] at h
  rwa [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos L.qpos _)]

lemma far_connected (L : Buffer (correctionBound η (β/2)))
    (ha : Before a A) (hz : gibbs (η.HZ 0 (n+1)) β A = 0)
    (hb : After b B) (he : b ≤ n) (hs : a+2*r+1 ≤ b)
    {W : Obs d (n+1)} (hw : After b W) :
    ‖connected (η.HZ 0 (n+1)) β W (A*B)‖ ≤ 2*L.coeff*‖W‖*‖A‖*‖B‖*L.q⁻¹^r := by
  have hc := commute_separate (ha.weaken (by omega : a ≤ b)) hw
  have hq := L.qpos
  have hL := L.coeff_pos
  rw [connected,← Matrix.mul_assoc,← hc.eq,Matrix.mul_assoc]
  refine (norm_sub_le _ _).trans ((add_le_add
    (left_average_decay L ha hz (hw.mul hb) he hs)
    ((norm_mul_le _ _).trans (mul_le_mul (norm_gibbs_le _ _ _ (η.HZ_conjTranspose _ _))
      (left_average_decay L ha hz hb he hs) (norm_nonneg _) (norm_nonneg _)))).trans ?_)
  refine le_trans (add_le_add (b:=L.coeff*‖A‖*(‖W‖*‖B‖)*L.q⁻¹^r) ?_ le_rfl) ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_mul_le W B) (by positivity)) (by positivity)
  · apply le_of_eq
    ring

lemma far_last_change (hp : pᴴ = p)
    (L : Buffer (correctionBound η (β/2))) (hl : 1/2 ≤ ρ) (hq : L.q⁻¹ ≤ ρ)
    (ha : Before a A) (hz : gibbs (η.HZ 0 (n+1)) β A = 0)
    (hb : After b B) (he : b+r ≤ n) (hs : a+2*r+1 ≤ b) :
    ‖gibbs (η.HZ 0 (n+1) + loc (Fin.last n) p) β (A*B) -
      gibbs (η.HZ 0 (n+1)) β (A*B)‖ ≤
      2*boundaryPrice L ‖p‖ * ‖A‖ * ‖B‖ * ρ^r := by
  let P := price η (-β) ‖p‖
  have hP : 0 < P := price_pos η (-β) _
  have hq' := L.qpos
  have hc := L.coeff_pos
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) hl
  have h := (lastField_perturbation hp n).stability η β (A*B) (r:=r) (by omega)
    (D:=2*L.coeff*(2*P)*‖A‖*‖B‖*L.q⁻¹^r)
  rw [free,lastField,← map_add,gibbs_hom] at h
  refine (h ?_).trans ?_
  · intro W hw hw'
    have hW : After b W := by
      intro j hj
      apply hw
      simp only [offset,endSite,ite_true,Fin.val_last]
      omega
    refine (far_connected L ha hz hb (by omega) hs hW).trans ?_
    change ‖W‖ ≤ 2*P at hw'
    gcongr
  · change (2 * (P * (1/2)^r) * ‖A*B‖ +
      2*L.coeff*(2*P)*‖A‖*‖B‖*L.q⁻¹^r) * (2*P) ≤ _
    refine le_trans (b:=(2*(P*ρ^r)*(‖A‖*‖B‖)+
      2*L.coeff*(2*P)*‖A‖*‖B‖*ρ^r)*(2*P)) ?_ ?_
    · gcongr
      exact norm_mul_le _ _
    · refine le_trans (b:=(4*(P*ρ^r)*(‖A‖*‖B‖)+
        2*L.coeff*(2*P)*‖A‖*‖B‖*ρ^r)*(2*P)) ?_ ?_
      · gcongr
        norm_num
      · unfold boundaryPrice P
        exact le_of_eq (by ring)



lemma last_change_uniform (hp : pᴴ = p) (hz : ZeroSpin η β q)
    (L : Buffer (correctionBound η (β/2))) (hl : 1/2 ≤ ρ) (hq : L.q⁻¹ ≤ ρ)
    (i j : Fin (n+1)) (hi : i.val+5*r+3 ≤ n) :
    ‖gibbs (η.HZ 0 (n+1) + loc (Fin.last n) p) β (loc i q * loc j q) -
      gibbs (η.HZ 0 (n+1)) β (loc i q * loc j q)‖ ≤
      2*boundaryPrice L ‖p‖ * ‖q‖ * ‖q‖ * ρ^r := by
  let b := i.val+1+2*r+1
  have hρ : 0 < ρ := by linarith
  have hb := boundaryPrice_pos L ‖p‖
  have h₁ := norm_loc_op_le i q
  have h₂ := norm_loc_op_le j q
  by_cases hj : j.val < b
  · have ha : Before b (loc i q * loc j q) :=
      ((loc_before i q).weaken (by unfold b; omega)).mul ((loc_before j q).weaken hj)
    refine (last_field_change η β hp L hl hq ha (r:=r) (by unfold b; omega)).trans ?_
    rw [mul_assoc (2*_) ‖q‖]
    have hf := (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hf (norm_nonneg _) (by positivity))
      (by positivity)
  · refine (far_last_change (b:=b) (r:=r) hp L hl hq (loc_before i q) (hz (n+1) i)
      ((loc_after j q).weaken (le_of_not_gt hj)) (by unfold b; omega) le_rfl).trans ?_
    gcongr

/-- Sums with at most one term per site are insensitive to the last
field if one of the two centred spins stays in the left half. -/
theorem sum_last_change (hp : pᴴ = p) (hz : ZeroSpin η β q)
    (I : ∀ n, Finset (Fin (n+1))) (x y : ∀ n, Fin (n+1) → Fin (n+1))
    (hx : ∀ n, ∀ i ∈ I n, 2*(x n i).val ≤ n+2) :
    Tendsto (fun n => gibbs (η.HZ 0 (n+1) + loc (Fin.last n) p) β
      (∑ i ∈ I n, loc (x n i) q * loc (y n i) q) -
      gibbs (η.HZ 0 (n+1)) β (∑ i ∈ I n, loc (x n i) q * loc (y n i) q))
      atTop (𝓝 0) := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η (β/2))
  let ρ := max (1/2:ℝ) L.q⁻¹
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ' : ρ < 1 := max_lt (by norm_num) (inv_lt_one_of_one_lt₀ L.rate)
  have hb := boundaryPrice_pos L ‖p‖
  let D := 2*boundaryPrice L ‖p‖ * ‖q‖ * ‖q‖
  have hd : 0 ≤ D := by unfold D; positivity
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 hρ.le hρ'
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ'
  have ht : Tendsto (fun k : ℕ => (16*(k:ℝ)+16)*(D*ρ^k)) atTop (𝓝 0) := by
    have hh := ((h₁.add h₂).const_mul 16).mul_const D
    simp only [mul_zero,zero_add,zero_mul,pow_one] at hh
    exact hh.congr fun k => by ring
  refine squeeze_zero_norm' ?_ (ht.comp (Nat.tendsto_div_const_atTop (n:=16) (by norm_num)))
  filter_upwards [eventually_ge_atTop 32] with n hn
  rw [gibbs_sum,gibbs_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i hi =>
    last_change_uniform hp hz L (le_max_left _ _) (le_max_right _ _) _ _
      (r:=n/16) (by have := hx n i hi; omega)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hd (pow_nonneg hρ.le _))
  have hcard := (card_le_univ (I n)).trans_eq (Fintype.card_fin _)
  exact_mod_cast (show (I n).card ≤ 16*(n/16)+16 by omega)


end Kpz.ThermalState
