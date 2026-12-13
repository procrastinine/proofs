import Kpz.Profile.ScatterMomentMixedForm
import Kpz.Profile.ScatterMomentTest
import Kpz.Profile.ScatterMomentSelect

/-!
# A finite-momentum lower bound from a pair of rectangular rows

The mixed term adds a positive contribution controlled by the finite
crossing loss. Two explicit errors arise from the central coefficient
and the difference between the lattice phase and its quadratic limit.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
  Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Kpz.LaxFamily Scatter Scatter.RectangleModule Cut

variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {q : Matrix (Fin d) (Fin d) ℂ} {W u h t : ℝ}

lemma phase_length (hW : 1 ≤ W) (k : ℝ) :
    ‖1-((1-1/W:ℝ):ℂ)*rowPhase k‖ = √(1+W*(W-1)*Dk k^2)/W := by
  have hw := zero_lt_one.trans_le hW
  have hm : 0 ≤ W-1 := by linarith
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [rowPhase,norm_one_sub_sq,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

lemma row_pair_length (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (hP : S.h = swapM) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hu : 0 ≤ u) (k : ℝ) :
    let T := fun v => (R.realGate S hS ha.le ha₁ v).Tf k
    let W := rowDenom a s u
    ‖derivativePair q k (T u)-derivativePair q k (T (-u))‖ =
      4*u*rowVariance d a s*Dk k^2/(W*√(1+W*(W-1)*Dk k^2)) := by
  intro T W
  have hw : 1 ≤ W := rowDenom_ge ha₁ hs u
  have hw' := zero_lt_one.trans_le hw
  have hm : 0 ≤ W-1 := by linarith
  have hγ := rowVariance_pos S.two_le ha₁ ha hs
  unfold T
  rw [derivativePair_row R hS ha₁ ha hP hs hh h₀ ht,
    derivativePair_row R hS ha₁ ha hP hs hh h₀ ht,rowDenom_neg,←sub_mul,← Complex.ofReal_sub]
  have he : Dk k^2 * (2*u/W^2) * rowVariance d a s -
      Dk k^2 * (2*(-u)/W^2) * rowVariance d a s = 4*u*rowVariance d a s*Dk k^2/W^2 := by ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    norm_div,rowPhase_norm,phase_length hw]
  field_simp

lemma crossed_lower {L B γ : ℝ} (hW : 1 ≤ W) (hu : 0 ≤ u)
    (hl : B ≤ L) (hm : L ≤ 2*γ) (h₀ : 0 ≤ L) (k : ℝ) :
    4*u*B/(W*(1+W*(W-1)*Dk k^2)) - 4*u*γ*Dk k^2 ≤
      4*u/W^2*L*rowKernel W k := by
  let P := 1+W*(W-1)*Dk k^2
  have hw := zero_lt_one.trans_le hW
  have hp : 1 ≤ P := le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg hw.le (sub_nonneg.mpr hW)) (sq_nonneg _))
  have hp' := zero_lt_one.trans_le hp
  calc
    _ ≤ 4*u*L/(W*P) - 2*u*L*Dk k^2/P := by
      refine sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl
        (by positivity)) (by positivity)) ?_
      refine (div_le_self (by positivity) hp).trans ?_
      rw [show 4*u*γ*Dk k^2 = 2*u*(2*γ)*Dk k^2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (sq_nonneg _)
    _ = _ := by
      change _ = 4*u/W^2*L*((W-W^2*Dk k^2/2)/P)
      field_simp
      ring

theorem finite_first (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (hu : 0 ≤ u) (k : ℝ)
    (hh : 0 ≤ h) (hp : 0 ≤ 1-2*h^2) (ht₀ : 0 < t) (he : t^2 = 1-h^2) :
    let W := rowDenom a s u
    let γ := rowVariance d a s
    let P := 1+W*(W-1)*Dk k^2
    (1-2*h^2)*(4*u*γ*Dk k^2/(W*√P)) + h*(Dk k^2*(4*u*lossBound d a s u/(W*P))) ≤
      2*t^3*freqMoment (Sk q k) 1 + h*(Dk k^2*(4*u*γ*Dk k^2+(6+4*d))) := by
  intro W γ P
  obtain ⟨S,hS,hP,_⟩ := permLaxFamilyExists d hd
  let R := exteriorRectangle ha.le s
  obtain ⟨Q,hQ,hQ₀,hQt,hL⟩ := select_charge R hS ha₁ ha hs u
  have hn := triad_first hQ hQ₀ hQt
    (row_timeInvariant R hS ha₁ ha hP (-u) k) (row_timeInvariant R hS ha₁ ha hP u k)
    (Gate.norm_Tf_le _ _) (Gate.norm_Tf_le _ _) hh hp ht₀ he
  rw [row_pair_length R hS hP ha₁ ha hs hQ hQ₀ hQt hu k,
    mixed_current_gram R hS ha₁ ha hP hs hQ hQ₀ hQt u k] at hn
  have hε := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (rowLag_zero_bound R hS ha₁ ha hP hs hQ hQ₀ hQt (-u) u))).1
  obtain ⟨hl,hm⟩ := rowLoss_range R hS ha₁ ha hQ hQ₀ hQt (-u) u
  have hK := crossed_lower (rowDenom_ge ha₁ hs u) hu hL hm hl k
  rw [(Kpz.Main.spectral_charge_independence hd hq h₀ ht hQ hQ₀ hQt k).1]
  unfold P γ W
  linear_combination hn + h*Dk k^2*hK + h*Dk k^2*hε

end Kpz.Profile.Optical
