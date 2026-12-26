import Kpz.ThermalRegister.SpinVariance

/-!
# The spin loss at real rapidity

The unweighted projection of a scattered generator is one half of
the mean squared change in that generator, divided by the register
Casimir. The phases on the edges give a lower bound in terms of the
largest edge gap and the rapidity.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {I : Type} [Fintype I] {P : PairSpectrum A S.V I}
  {root : I} {z : ℝ → I → ℂ} (h : P.Labels root z)

lemma spin_shift (hr : Rotates R A S.V) (hX : Commute R.R (Xof A))
    {z₀ : ℂ} (hz : ∀ b, trR (moved R S.V b) = z₀ • A.T b) :
    ∑ b, hn (moved R S.V b - siteR S.V b)^2 =
      2 * (z₀.re * (N*A.cT*hn (1:PairM α (Fin d))^2)) := by
  have h₁ : ip (1:PairM α (Fin d)) (Xof A) = 0 := by
    rw [ip_comm]
    simpa only [map_one,Matrix.mul_one] using pair_zero A (1:Matrix α α ℂ)
  have h₂ (b : Fin N) : ip (siteL A b) (moved R S.V b) =
      ip (1:PairM α (Fin d)) (moved R S.V b * siteL A b) := by
    rw [ip,ip,pairing,pairing,left_herm,conjTranspose_one,Matrix.one_mul,Matrix.trace_mul_comm]
  have h₃ : ip (1:PairM α (Fin d)) (siteOverlap R S) =
      ∑ b, ip (moved R S.V b) (siteR S.V b) := by
    rw [siteOverlap,ip_sum']
    simp only [ip,pairing,moved_herm,conjTranspose_one,Matrix.one_mul]
  have h₄ (D E F : PairM α (Fin d)) : ip D (E+F) = ip D E + ip D F := by
    rw [ip_comm,ip_add,ip_comm E,ip_comm F]
  have h₅ : ∑ b, hn (moved R S.V b)^2 =
      N*S.V.cT*hn (1:PairM α (Fin d))^2 := by simp only [moved,push_hn,right_spin_sum]
  simp_rw [sq_sub]
  rw [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,h₅,right_spin_sum,
    ← spin_sum A hz]
  simp_rw [h₂]
  rw [← ip_sum',moved_product hr hX,ip_sub',h₄,h₁,ip_scale',ip_self,h₃]
  ring

lemma x_on_site (A : Rep S.𝔤 α) :
    ∑ b, hn (adM (Xof A) (siteR S.V b))^2 =
      S.𝔤.Cadj * (S.V.cT*(N*A.cT)*hn (1:PairM α (Fin d))^2) := by
  have h₁ (b : Fin N) : adM (Xof A) (siteR S.V b) = adM (siteL A b) (Xof A) := by
    have h₂ : adM (Xof A) (siteL A b + siteR S.V b) = 0 :=
      sub_eq_zero.mpr (Xof_comm_E A b)
    rw [map_add,ad_apply,ad_apply] at h₂
    rw [ad_apply,ad_apply]
    exact (eq_neg_of_add_eq_zero_right h₂).trans (neg_sub _ _)
  simp_rw [h₁]
  rw [← mixed_size]
  exact eigen_energy (left_herm A) (pair_laplace A)

/-- Only the edges contribute to the displacement of a site spin. -/
lemma moved_shift (u : ℝ) (b : Fin N) (i j : I) :
    P.P i * (moved (spectralGate h u) S.V b - siteR S.V b) * P.P j =
      (z u i * star (z u j) - 1) • (P.P i * siteR S.V b * P.P j) := by
  rw [mul_sub,sub_mul,moved_block,sub_smul,one_smul]

lemma edge_shift (u : ℝ) {W : ℝ} (hg : ∀ ⦃i j⦄, P.graph.Adj i j → |P.x i-P.x j| ≤ W)
    (b : Fin N) :
    4 * hn (adM (Xof A) (siteR S.V b))^2 ≤
      (W^2+4*u^2) * hn (moved (spectralGate h u) S.V b - siteR S.V b)^2 := by
  change 4 * hn (adM (pairX A S.V) _)^2 ≤ _
  rw [x_energy P,← sum_blocks P (moved _ _ _ - _)]
  simp only [Finset.mul_sum,moved_shift,hn_smul,mul_pow]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h₀ : i = j
  · rw [h₀,sub_self,zero_pow two_ne_zero,zero_mul,mul_zero]
    positivity
  by_cases hb : P.P i * siteR S.V b * P.P j = 0
  · simp [hb,hn]
  have ht := (pow_le_pow_left₀ (abs_nonneg _) (hg (site_edge P i j h₀ b hb)) 2)
  rw [sq_abs] at ht
  have he := site_edge P i j h₀ b hb
  rw [label_ratio h u he,← mul_assoc,← mul_assoc,← phase_shift (sub_ne_zero.mpr (h.gaps he)) u]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
  linarith

theorem spin_loss (u : ℝ) {W : ℝ} (hg : ∀ ⦃i j⦄, P.graph.Adj i j → |P.x i-P.x j| ≤ W)
    {z₀ : ℂ} (hz : ∀ b, trR (moved (spectralGate h u) S.V b) = z₀ • A.T b)
    (ha : 0 < N*A.cT) :
    2*S.𝔤.Cadj*S.V.cT ≤ (W^2+4*u^2) * z₀.re := by
  have ht := sum_le_sum (s:=univ) fun b _ => edge_shift h u hg b
  rw [← Finset.mul_sum,← Finset.mul_sum,x_on_site,
    spin_shift (spectral_rotates h u) (spectral_mixed h u) hz] at ht
  have hv : 0 < hn (1:PairM α (Fin d)) := lt_of_le_of_ne (hn_nonneg _)
    (fun h => one_ne_zero (hn_eq_zero h.symm))
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ) < 2)
    (mul_pos ha (sq_pos_of_pos hv)))
  convert ht using 1 <;> ring

end Casimir

end Kpz.ThermalRegister
