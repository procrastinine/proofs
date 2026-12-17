import Kpz.ThermalRegister.CutMetric

/-!
# From the Gibbs norm to the operator norm on an interval

For fixed auxiliary registers the conversion factor grows at most
exponentially with the length of the interval. The factorial bound for
the relative weight is strong enough to absorb this loss.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma thermal_peak (H : Matrix ι ι ℂ) (β : ℝ) (X : Matrix ι ι ℂ) (h : Hᴴ = H) :
    ‖X‖ ≤ Fintype.card ι * Real.exp (|β| * ‖H‖) * thermalNorm H β X := by
  let Y := weight H (β/2)
  have hZ : Real.sqrt (partition H β).re = hr Y := by
    rw [show (partition H β).re = hr Y ^ 2 by
      rw [hr_sq,show Y = _ from rfl,weight_factor H β h,partition],
      Real.sqrt_sq (hr_nonneg _)]
  have h₁ : hr (1 : Matrix ι ι ℂ) ≤ Fintype.card ι := by
    have he : hr (1 : Matrix ι ι ℂ)^2 = Fintype.card ι := by
      simp [hr_sq,trace_one]
    rw [← Real.sqrt_sq (hr_nonneg (1 : Matrix ι ι ℂ)),he]
    exact Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast Fintype.card_pos))
  have hY : hr Y ≤ Real.exp (|β/2| * ‖H‖) * Fintype.card ι := by
    have he := hr_mul_le (D:=Y) (norm_nonneg _) (fun v =>
      Matrix.l2_opNorm_mulVec Y ((EuclideanSpace.equiv ι ℂ).symm v)) (1 : Matrix ι ι ℂ)
    rw [Matrix.mul_one] at he
    exact he.trans (mul_le_mul (norm_weight _ _) h₁ (hr_nonneg _) (Real.exp_pos _).le)
  have hX : hr (X*Y) = thermalNorm H β X * hr Y := by
    rw [thermalNorm_rep _ _ _ h,← hZ,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (partition_pos _ _ h)).ne']
    rfl
  have he : X = X * Y * weight H (-(β/2)) := by
    rw [Matrix.mul_assoc,show Y = weight H (β/2) from rfl,weight_mul_neg,Matrix.mul_one]
  have hu := thermalNorm_nonneg H β X
  calc
    ‖X‖ = ‖X * Y * weight H (-(β/2))‖ := congrArg norm he
    _ ≤ ‖X * Y‖ * ‖weight H (-(β/2))‖ := norm_mul_le _ _
    _ ≤ hr (X*Y) * Real.exp (|-(β/2)| * ‖H‖) :=
      mul_le_mul (Profile.Scatter.operator_le_hn _) (norm_weight _ _) (norm_nonneg _) (hr_nonneg _)
    _ ≤ thermalNorm H β X * (Real.exp (|β/2| * ‖H‖) * Fintype.card ι) *
        Real.exp (|β/2| * ‖H‖) := by rw [hX,abs_neg]; gcongr
    _ = _ := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
        show |β| * ‖H‖ = |β|/2 * ‖H‖ + |β|/2 * ‖H‖ by ring,Real.exp_add]
      ring

end Auxiliary

namespace Train

variable [NeZero d] [Nonempty α] {η : Bond d} (T : Train η R) (β : ℝ)

omit [Nonempty α] in
lemma cut_size (n k : ℕ) : ‖T.cut n k‖ ≤ n * ‖η.h‖ + T.B := by
  refine (turnBy_norm (R.Uk_unitary k).1 _).trans ((norm_add_le _ _).trans
    (add_le_add ((norm_siteHom _ _).trans ?_) (T.local_term n false).bound))
  rw [HZ_bonds]
  refine (norm_sum_le_of_le _ (fun _ _ => norm_bond η 0 _ _)).trans ?_
  simp

def baseCost :=
  (Fintype.card α:ℝ) * (d:ℝ)^3 * Real.exp (|β| * (2*‖η.h‖ + T.B))

lemma baseCost_pos : 0 < T.baseCost β := by
  have ha : 0 < Fintype.card α := Fintype.card_pos
  have hd : 0 < d := NeZero.pos _
  unfold baseCost
  positivity

lemma rms_to_op (n : ℕ) (X : Joint α d (edges n+1)) :
    ‖X‖ ≤ (T.baseCost β)^(n+1) * T.rms β n X := by
  refine (thermal_peak _ β X (T.centre_herm n)).trans
    (mul_le_mul_of_nonneg_right ?_ (T.rms_nonneg β n X))
  rw [baseCost,mul_pow,mul_pow,← pow_mul,← Real.exp_nat_mul,Fintype.card_prod,
    Nat.cast_mul,card_Cfg]
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.one_le
  have ha : 1 ≤ (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  have hb := (T.local_term n false).nonneg
  refine mul_le_mul (mul_le_mul (le_self_pow₀ ha (by omega))
    (pow_le_pow_right₀ hd (by unfold edges; omega)) (by positivity) (by positivity))
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  refine (mul_le_mul_of_nonneg_left (T.cut_size (edges n) (n+2)) (abs_nonneg β)).trans ?_
  rw [mul_left_comm (↑(n+1:ℕ)) |β|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold edges
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hb]

end Train
end Kpz.ThermalTransport
