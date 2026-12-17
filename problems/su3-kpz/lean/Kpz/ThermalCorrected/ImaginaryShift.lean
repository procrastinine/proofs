import Kpz.ThermalCorrected.ImaginaryCost
import Kpz.ThermalCorrected.SignalChange
import Kpz.ThermalRegister.CutConjugate

/-!
# Carrying the imaginary-time primitive through a row

An error in the train relation changes a squared Gibbs norm by a
multiple of the operator norm squared. This permits using polynomial
bounds on the operator at this step, even when the required Gibbs
norm estimate is much smaller.
-/

noncomputable section

open Matrix MeasureTheory Filter Set Kpz.ThermalCurrent Kpz.ThermalState Kpz.Singlet Kpz.Lax
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

open timeSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ} {β L : ℝ}

open scoped Matrix.Norms.L2Operator
open Kpz.Yangian.Corrected.Window Weighted

namespace FiniteRow

variable [Nonempty ι] {μ : Measure ℝ} {T D t : ℝ}

open Auxiliary

theorem thermal_shift (hh : Hᴴ = H) (hk : Kᴴ = K) (U : unitary (M ι)) (X : M ι)
    (he : 2*|β| *‖(U:M ι)*H-K*U‖*‖X‖^2 ≤ 1) :
    thermalNorm H β (conjugate U⁻¹ X) ≤ thermalNorm K β X + 1 := by
  let V : M ι := (U⁻¹ : unitary (M ι))
  have hv : Vᴴ * V = 1 := (U⁻¹).2.1
  have hr : (conjugate U⁻¹ K)ᴴ = conjugate U⁻¹ K := by
    change (turnBy V K)ᴴ = turnBy V K
    rw [← turnBy_star,hk]
  let Y := conjugate U⁻¹ X
  have hy : gibbs (conjugate U⁻¹ K) β (Yᴴ*Y) = gibbs K β (Xᴴ*X) := by
    change gibbs (turnBy V K) β ((turnBy V X)ᴴ * turnBy V X) = _
    rw [← turnBy_star,← turnBy_mul hv,← turnBy_gibbs hv]
  have ht := (Complex.re_le_norm _).trans
    (WeightVariation.gibbs_lipschitz hh hr β (Yᴴ*Y))
  rw [Complex.sub_re,hy,change_energy,Matrix.l2_opNorm_conjTranspose_mul_self,
    show ‖Y‖ = ‖X‖ from norm_conjugate U⁻¹ X] at ht
  apply le_of_sq_le_sq _ (add_nonneg (thermalNorm_nonneg _ _ _) zero_le_one)
  rw [thermalNorm_sq _ _ _ hh,add_sq,thermalNorm_sq _ _ _ hk]
  change (gibbs H β (Yᴴ*Y)).re ≤ _
  linarith [thermalNorm_nonneg K β X]

theorem correction_bound {r a m : ℕ} {X : M ι}
    (hk : Kᴴ = K) (hr : 1 ≤ r) (ha : a ≤ 2^m) (hd : 0 ≤ D)
    (hx : thermalNorm K β X ≤ D*Real.sqrt (↑(r^a)))
    (h : ∀ t : ℝ, |t| ≤ 2^m * |β| → ‖imaginary K t X‖ ≤ D*↑(r^a)) :
    thermalNorm K β (correction K β X) ≤
      |β| * (D * Real.sqrt (↑(r^a)) * Real.sqrt r) := by
  apply correction_thermal hk
  intro t ht
  refine imaginary_iterate hk hk (Commute.refl _) (by positivity)
    (Real.sqrt_nonneg _) hx m ?_
  refine (h _ (by rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^m)];gcongr)).trans ?_
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hel : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr'
  calc
    _ = D * (Real.sqrt (↑(r^a)) * Real.sqrt (↑(r^a))) := by
      rw [Real.mul_self_sqrt (by positivity)]
    _ = D * Real.sqrt (↑(r^a)) * Real.sqrt r^a := by
      rw [mul_assoc]
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (r:ℝ)) a),← pow_mul,
        mul_comm a 2,pow_mul,Real.sq_sqrt (by positivity),Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hel ha) (by positivity)

omit [Nonempty ι] in
theorem corrected_error (U : unitary (M ι)) (A B J : M ι) (β : ℝ)
    (ha : spinDeriv H A = -J) (hb : spinDeriv K B = -J) :
    ‖spinDeriv H (carried U A (B - correction K β J)) -
        (conjugate U⁻¹ (imagAverage K β J) - J)‖ ≤
      2*‖(U:M ι)*H-K*U‖*(‖B‖+‖correction K β J‖) := by
  have he := primitive B J (correction K β J) K hb
  rw [correction_derivative,add_sub_cancel] at he
  exact (error U A _ J _ H K ha he).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity))

end FiniteRow
end Kpz.ThermalTransport

