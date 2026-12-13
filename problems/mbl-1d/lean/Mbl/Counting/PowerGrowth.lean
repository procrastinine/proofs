module

public import Mbl.Counting.PowerExterior

/-!
# Growth of the two angular costs

The finite comparison permits a different Hamiltonian in the larger
region. Only the corrected short average and the local derivative
remainder need be compared between the regions. All trace terms
involving the added energy and current are estimated separately.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Mbl.Memory.Ising Mbl.Memory.ProductSystem ScaleDecay

section Norm

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {X Y : Matrix K K ℂ} {D ε : ℝ}

/-- Error budget for squaring an operator approximation. -/
def squareError (D ε : ℝ) := (2*D + ε)*ε

theorem squareError_nonneg (hd : 0 ≤ D) (he : 0 ≤ ε) : 0 ≤ squareError D ε := by
  unfold squareError
  positivity

theorem square_lipschitz (hx : ‖X‖ ≤ D) (he : ‖X-Y‖ ≤ ε) :
    hsSq X ≤ hsSq Y + squareError D ε := by
  have hd := (norm_nonneg _).trans hx
  have hp := (norm_nonneg _).trans he
  have hy : ‖Y‖ ≤ D + ε := by
    have hh := norm_sub_norm_le Y X
    rw [norm_sub_rev] at hh
    linarith only [hh,hx,he]
  have h₁ : ‖tau ((X-Y)*star X)‖ ≤ ε*D := by
    refine (norm_pair _ _).trans ?_
    rw [norm_star]
    exact mul_le_mul he hx (norm_nonneg _) hp
  have h₂ : ‖tau (Y*star (X-Y))‖ ≤ (D+ε)*ε := by
    refine (norm_pair _ _).trans ?_
    rw [norm_star]
    exact mul_le_mul hy he (norm_nonneg _) (by positivity)
  have h := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [← tau_add,star_sub,show (X-Y)*star X+Y*(star X-star Y) = X*star X-Y*star Y by
    noncomm_ring,tau_sub,density_trace,density_trace,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at h
  unfold squareError
  linarith only [le_abs_self (hsSq X-hsSq Y),h]

/-- The angular and current costs for a single angle. -/
def cost (H M J : Matrix K K ℂ) (u a : ℝ) :=
    hsSq (slope H M u a) + hsSq (J*short H M u a)

omit [Nonempty K] in
theorem cost_nonneg (H M J : Matrix K K ℂ) (u a : ℝ) : 0 ≤ cost H M J u a :=
  add_nonneg (hsSq_nonneg _) (hsSq_nonneg _)

variable {H M : Matrix K K ℂ} {u : ℝ}

theorem cost_bound (hH : H.IsHermitian) (hM : M.IsHermitian)
    (J : Matrix K K ℂ) (hu : 0 < u) (a : ℝ) :
    cost H M J u a ≤ ‖M‖^2 + ‖J‖^2 := by
  refine add_le_add ((hsSq_le_sq_opNorm _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (slope_bound hH hM hu a) 2))
    ((hsSq_le_sq_opNorm _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2))
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (short_bound hH hM hu a))

theorem cost_integrable (hH : H.IsHermitian) (hM : M.IsHermitian)
    (J : Matrix K K ℂ) (hu : 0 < u) : Integrable (cost H M J u) angle := by
  have hc : Continuous (cost H M J u) := (hs_continuous.comp
    (slope_continuous hH M u)).add
      (hs_continuous.comp (continuous_const.mul (short_continuous hH M u)))
  refine Integrable.of_bound hc.aestronglyMeasurable (‖M‖^2 + ‖J‖^2)
    (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (cost_nonneg _ _ _ _ _)]
  exact cost_bound hH hM _ hu a

theorem short_integrable (hH : H.IsHermitian) (hM : M.IsHermitian) (hu : 0 < u) :
    Integrable (fun a => hsSq (short H M u a)) angle :=
  Integrable.of_bound (hs_continuous.comp (short_continuous hH M u)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun a =>
      (Real.norm_of_nonneg (hsSq_nonneg _)).le.trans (short_sq_le hH hM hu a))

end Norm

section Comparison

variable {I : Type*} {σ : I → Type*} [DecidableEq I] [Fintype I]
    [∀ i, DecidableEq (σ i)] [∀ i, Fintype (σ i)] [Nonempty (Config σ)]
    {H M J Q R B : Op σ} {S : Finset I} {C D u a ε η : ℝ}

/-- Stability of the extensive derivative under adding sites.
Here Q and R are the Hamiltonian and measured energy in the smaller box. -/
theorem slope_enlarge (hH : H.IsHermitian) (hM : M.IsHermitian)
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) (hqs : OnSites S Q) (hrs : OnSites S R)
    (hD : Exterior S (M-R) D) (hu : 0 < u)
    (he : ‖corrected H M u a - corrected Q R u a‖ ≤ ε)
    (hr : ‖rest H M u a - rest Q R u a‖ ≤ η) :
    hsSq (slope H M u a) ≤ hsSq (slope Q R u a) + D*hsSq (short Q R u a) +
      squareError ‖M‖ (‖M‖*ε+η) := by
  let X := M*corrected H M u a + rest H M u a
  let Y := R*corrected Q R u a + rest Q R u a
  let A := corrected H M u a
  let F := corrected Q R u a
  have hx : ‖X‖ ≤ ‖M‖ := by
    unfold X
    rw [← slope_rest hH,norm_smul,Complex.norm_I,one_mul,
      CStarRing.norm_mul_mem_unitary _ (propagator_unitary hM.isSelfAdjoint _)]
    exact slope_bound hH hM hu a
  have hy : OnSites S Y := by
    unfold Y
    rw [← slope_rest hQ]
    exact ((local_slope hQ hqs hrs _ _).mul (local_phase hrs _)).smul _
  have ht : ‖X - (Y+(M-R)*F)‖ ≤ ‖M‖*ε+η := by
    rw [show X - (Y+(M-R)*F) = M*(A-F)+(rest H M u a-rest Q R u a) by
      unfold X Y A F; noncomm_ring]
    exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))) hr)
  have hg := (square_lipschitz hx ht).trans
    (add_le_add (hD.enlarge hy (local_corrected hQ hqs hrs _ _)) le_rfl)
  unfold X Y F at hg
  rw [slope_square hH hM,slope_square hQ hR,
    corrected,hsSq_mul_unitary (propagator_unitary hR.isSelfAdjoint _)] at hg
  exact hg

/-- The current cost has the same extension estimate and does not
involve the derivative remainder. -/
theorem current_enlarge (hH : H.IsHermitian) (hM : M.IsHermitian)
    (hQ : Q.IsHermitian) (hR : R.IsHermitian) (hqs : OnSites S Q) (hrs : OnSites S R)
    (hbs : OnSites S B) (hC : Exterior S (J-B) C) (hu : 0 < u)
    (he : ‖corrected H M u a - corrected Q R u a‖ ≤ ε) :
    hsSq (J*short H M u a) ≤ hsSq (B*short Q R u a) + C*hsSq (short Q R u a) +
      squareError ‖J‖ (‖J‖*ε) := by
  let F := corrected Q R u a
  have hx : ‖J*corrected H M u a‖ ≤ ‖J‖ := by
    rw [corrected,← mul_assoc,CStarRing.norm_mul_mem_unitary _
      (propagator_unitary hM.isSelfAdjoint _)]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (short_bound hH hM hu a))
  have ht : ‖J*corrected H M u a - (B*F+(J-B)*F)‖ ≤ ‖J‖*ε := by
    rw [sub_mul,add_sub_cancel,← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hf := local_corrected hQ hqs hrs u a
  have hg := (square_lipschitz hx ht).trans (add_le_add (hC.enlarge (hbs.mul hf) hf) le_rfl)
  unfold F at hg
  rw [current_square hM,current_square hR,corrected,
    hsSq_mul_unitary (propagator_unitary hR.isSelfAdjoint _)] at hg
  exact hg

end Comparison

/-- Weighted mean square of the short average at scale u. -/
def shortWeight {K : Type*} [Fintype K] [DecidableEq K] (H M : Matrix K K ℂ) (u : ℝ) :=
    ∫ a, hsSq (short H M u a) ∂angle

/-- Sum of the squared angular derivative cost and the current cost. -/
def total {K : Type*} [Fintype K] [DecidableEq K] (H M J : Matrix K K ℂ) (u : ℝ) :=
    ∫ a, cost H M J u a ∂angle

section Growth

variable {I : Type*} {σ : I → Type*} [DecidableEq I] [Fintype I]
    [∀ i, DecidableEq (σ i)] [∀ i, Fintype (σ i)] [Nonempty (Config σ)]
    {H M J Q R B : Op σ} {S : Finset I} {C D u ε η δ : ℝ}

omit [Nonempty (Config σ)] in
lemma Exterior.nonneg {A : Op σ} (h : Exterior S A C) : 0 ≤ C := by
  obtain ⟨_,W,_,_,hw⟩ := h.decomposition
  exact (mul_nonneg (by norm_num) (add_nonneg (hsSq_nonneg W) (sq_nonneg _))).trans hw

/-- Weighted dyadic growth with coefficient one on the old cost.
The only local approximations are for the corrected short average,
the local derivative remainder and the change of the second moment.
They are needed only inside the interval of angles from −u to u. -/
theorem total_growth (hH : H.IsHermitian) (hM : M.IsHermitian)
    (hJ : J.IsHermitian) (hQ : Q.IsHermitian) (hR : R.IsHermitian)
    (hqs : OnSites S Q) (hrs : OnSites S R) (hbs : OnSites S B)
    (hC : Exterior S (J-B) C) (hD : Exterior S (M-R) D) (hu : 0 < u)
    (he : ∀ a : ℝ, |a| ≤ u → ‖corrected H M u a - corrected Q R u a‖ ≤ ε)
    (hr : ∀ a : ℝ, |a| ≤ u → ‖rest H M u a - rest Q R u a‖ ≤ η)
    (hm : ∀ a : ℝ, |a| ≤ u → ‖tau (short H M u a * star (short H M u a) *
        (coords (propagator H u) (J^2)-J^2))‖ ≤ δ) :
    total H M J (2*u) ≤ total Q R B u + (C+D)*shortWeight Q R u +
      (squareError ‖M‖ (‖M‖*ε+η) + squareError ‖J‖ (‖J‖*ε) + δ/2) +
      (‖M‖^2+‖J‖^2)*Real.exp (-u) := by
  have h0 : |(0:ℝ)| ≤ u := by simpa using hu.le
  have hε := (norm_nonneg _).trans (he 0 h0)
  have hη := (norm_nonneg _).trans (hr 0 h0)
  have hδ := (norm_nonneg _).trans (hm 0 h0)
  let e := squareError ‖M‖ (‖M‖*ε+η) + squareError ‖J‖ (‖J‖*ε) + δ/2
  have he' : 0 ≤ e := add_nonneg (add_nonneg
    (squareError_nonneg (norm_nonneg _) (by positivity))
    (squareError_nonneg (norm_nonneg _) (by positivity))) (by positivity)
  have h1 := cost_integrable hH hM J (show 0 < 2*u by positivity)
  have h2 := cost_integrable hQ hR B hu
  have h3 := (short_integrable hQ hR hu).const_mul (C+D)
  have hc (a : ℝ) (ha : |a| ≤ u) :
      cost H M J (2*u) a - cost Q R B u a - (C+D)*hsSq (short Q R u a) ≤ e := by
    have hx := slope_enlarge hH hM hQ hR hqs hrs hD hu (he a ha) (hr a ha)
    have hy := current_enlarge hH hM hQ hR hqs hrs hbs hC hu (he a ha)
    unfold cost e
    linarith only [hx,hy,short_step hH hJ M u a,hm a ha]
  have hb (a : ℝ) :
      cost H M J (2*u) a - cost Q R B u a - (C+D)*hsSq (short Q R u a) ≤ ‖M‖^2+‖J‖^2 :=
    (sub_le_self _ (mul_nonneg (add_nonneg hC.nonneg hD.nonneg) (hsSq_nonneg _))).trans
      ((sub_le_self _ (cost_nonneg _ _ _ _ _)).trans (cost_bound hH hM J (by positivity) _))
  have ht := angle_truncate hu.le ((h1.sub h2).sub h3) he' hc hb
  rw [integral_sub' (h1.sub h2) h3,integral_sub' h1 h2,integral_const_mul] at ht
  unfold total shortWeight
  unfold e at ht
  linarith only [ht]

end Growth

end Mbl.Counting.Power
