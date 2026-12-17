import Kpz.ThermalVertex.Single

/-!
# A uniform obstruction to reversal of the spin

The coupling times the total spin is conserved by every invariant
gate. Its scalar product with the site spin is nonzero, even when
the register and the site are inequivalent. Projection onto this
one conserved observable prevents a nearly perfect sign reversal.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}


theorem ms_cauchy (X Y : Mat α) :
    (ntr (Xᴴ * Y)).re ^ 2 ≤ ms X * ms Y := by
  by_cases h : Y = 0
  · subst Y
    rw [Matrix.mul_zero,ntr_zero,Complex.zero_re,ms_zero,mul_zero]
    norm_num
  have hp := ms_pos h
  let b := (ntr (Xᴴ * Y)).re
  have hq := ms_nonneg (X - ((b / ms Y : ℝ):ℂ) • Y)
  rw [ms_sub,ms_real_smul,mul_smul_comm,ntr_smul,Complex.re_ofReal_mul] at hq
  change 0 ≤ ms X + (b/ms Y)^2 * ms Y - 2 * (b/ms Y * b) at hq
  field_simp at hq
  change b^2 ≤ _
  linarith

theorem ms_overlap (U X D : Mat α) (hu : Uᴴ * U = 1) (hc : Commute U X) :
    (2 * (ntr (Xᴴ * D)).re)^2 ≤ ms X * ms (D + Uᴴ * D * U) := by
  have he : Xᴴ * Uᴴ = Uᴴ * Xᴴ := by
    rw [← conjTranspose_mul,← conjTranspose_mul,hc.eq]
  have ha : ntr (Xᴴ * (Uᴴ * D * U)) = ntr (Xᴴ * D) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,he,Matrix.mul_assoc,
      ntr_mul_comm Uᴴ,Matrix.mul_assoc,Matrix.mul_assoc D,mul_eq_one_comm.mp hu,Matrix.mul_one]
  have h := ms_cauchy X (D + Uᴴ * D * U)
  rw [Matrix.mul_add,ntr_add,ha,Complex.add_re,← two_mul] at h
  exact h

def witness (A : Rep G α) (V : Rep G (Fin d)) (b : Fin N) :=
  (siteL A b + siteR V b) * pairX A V

theorem witness_overlap (A : Rep G α) (V : Rep G (Fin d)) (b : Fin N) :
    ntr ((witness A V b)ᴴ * siteR V b) = ((A.cT * V.cT:ℝ):ℂ) := by
  rw [witness,conjTranspose_mul,Matrix.mul_assoc,pairX,conjTranspose_sum,
    Finset.sum_mul,ntr_sum]
  have he (j : Fin N) :
      ntr ((A.T j ⊗ₖ V.T j)ᴴ * ((siteL A b + siteR V b)ᴴ * siteR V b)) =
        if j = b then ((A.cT * V.cT:ℝ):ℂ) else 0 := by
    simp only [siteL,siteR,conjTranspose_add,conjTranspose_kronecker,
      conjTranspose_one,A.herm,V.herm,Matrix.add_mul,Matrix.mul_add,
      ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,ntr_add,ntr_kronecker,
      A.trace_orth,V.trace_orth,A.ntr_T,zero_mul,add_zero]
    split <;> simp
  simp_rw [he]
  simp

variable [Nonempty α] [NeZero d]

theorem witness_cost (A : Rep G α) (V : Rep G (Fin d)) (b : Fin N)
    {M : ℝ} (hx : ‖pairX A V‖ ≤ M) :
    ms (witness A V b) ≤ M^2 * (A.cT + V.cT) := by
  refine (ms_mul_right hx _).trans_eq ?_
  have hh : ms (siteL A b : PairM α (Fin d)) = A.cT := by
    rw [ms,siteL,conjTranspose_kronecker,conjTranspose_one,A.herm,← mul_kronecker_mul,
      Matrix.one_mul,ntr_kronecker,ntr_one,mul_one,A.trace_orth,ite_eq_left rfl,Complex.ofReal_re]
  have ho : ntr ((siteL A b)ᴴ * siteR V b) = 0 := by
    rw [siteL,siteR,conjTranspose_kronecker,conjTranspose_one,A.herm,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,ntr_kronecker,A.ntr_T,zero_mul]
  rw [ms_add_orth ho,hh,site_ms]

/-- This estimate does not use the exchange equation. -/
theorem return_bound (h : Rotates R A V) (b : Fin N)
    {M : ℝ} (hx : ‖pairX A V‖ ≤ M) :
    (2 * (A.cT * V.cT))^2 ≤ M^2 * (A.cT + V.cT) *
      (4 * V.cT - ms (adM (siteR V b) R.R)) := by
  have hc : Commute R.R (witness A V b) := (h b).mul_right (coupling_comm h)
  have he := (ms_overlap R.R _ (siteR V b) R.unit_left hc).trans
    (mul_le_mul_of_nonneg_right (witness_cost A V b hx) (ms_nonneg _))
  rwa [witness_overlap,Complex.ofReal_re,ms_return R.unit_left,site_ms] at he

theorem Mode.return_bound {a : ℝ} (h : Mode V R a) (hr : Rotates R A V)
    (hv : 0 < V.cT) (ha : V.cT ≤ A.cT) (b : Fin N) {M : ℝ}
    (hx : ‖pairX A V‖ ≤ M) :
    A.cT * V.cT ≤ M^2 * (2-a) := by
  have hp := hv.trans_le ha
  have he := ThermalVertex.return_bound hr b hx
  rw [h.change] at he
  have hs := ms_nonneg (siteR V b + R.Rᴴ * siteR V b * R.R)
  rw [ms_return R.unit_left,site_ms,h.change] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 4 * A.cT * V.cT by positivity)
  linarith only [he,mul_nonneg (mul_nonneg (sq_nonneg M) (sub_nonneg.mpr ha)) hs]

end Kpz.ThermalVertex
