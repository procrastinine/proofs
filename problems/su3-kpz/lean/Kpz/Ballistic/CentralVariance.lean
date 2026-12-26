import Kpz.Ballistic.GibbsDeficit

/-!
# Fluctuations along the center of the centralizer

We compare the thermal variance to the second moment around the charge
of a vector of maximal polarization. The spectral gap comparison is
uniform over the auxiliary representations.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

namespace Gaps

variable {α : Type} [Fintype α] [DecidableEq α] {H K X : Mat α}
    {J : Type} [Fintype J] (R : Resolution (two H K) J)

variable [Nonempty α]

lemma dev_bound {C : ℝ} (hC : 0 < C) (i : J)
    (hi : ∀ j, R.value j false ≤ R.value i false)
    (hs : ∀ j, |R.value j true - R.value i true| ≤ C * (R.value i false - R.value j false)) :
    deviation (-H) 1 K ≤ C * Real.sqrt (error (Fintype.card α)) := by
  have hK : Kᴴ = K := selfadjoint R true
  let X := K - (R.value i true:ℂ) • (1 : Mat α)
  have hx : Xᴴ = X := by simp [X,hK]
  have he (j : J) : X * R.P j = ((R.value j true - R.value i true:ℝ):ℂ) • R.P j := by
    unfold X
    rw [Matrix.sub_mul,show K * R.P j = _ from R.eigen j true,
        Matrix.smul_mul,Matrix.one_mul,Complex.ofReal_sub,sub_smul]
  have hw (j : J) : X * X * R.P j = (((R.value j true - R.value i true)^2:ℝ):ℂ) • R.P j := by
    rw [Matrix.mul_assoc,he,Matrix.mul_smul,he,smul_smul,Complex.ofReal_pow,pow_two]
  have hH : (-H)ᴴ = -H := by simp [herm_first R]
  rw [← deviation_scalar 1 hH _ (R.value i true)]
  refine (deviation_le _ _ X hH).trans ?_
  rw [hx,prob_eval R _ hw]
  refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [mul_pow,Real.sq_sqrt (error_pos _).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((second R i hi).trans (sub_le_self _ zero_le_one)) (sq_nonneg C))
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_assoc,← mul_pow,← sq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hs j) 2) (prob_pos R j).le

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}


lemma central_dev [NeZero d] (hv : V.cT ≠ 0) (hq : q ∈ Drude.center 𝔤 p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} [NeZero m] (D : Rep 𝔤 (Fin m)),
      deviation (-(D.act p)) 1 (D.act q) ≤ C * Real.sqrt (error m) := by
  obtain ⟨C,hC,hs⟩ := splits hv hq
  refine ⟨C,hC,?_⟩
  intro m hm D
  obtain ⟨J,_,⟨R⟩⟩ := resolve_two (D.act_herm p) (D.act_herm q)
    (Kpz.ThermalOrder.Boundary.commute_of_bracket
      (mem_centralizer.mp (Drude.center_le 𝔤 p hq))).symm
  obtain ⟨i,hi⟩ := maximum R
  simpa only [Fintype.card_fin] using dev_bound R hC i hi (deficit R hs i hi)

end Gaps

end Kpz.Ballistic
