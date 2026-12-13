import Kpz.Profile.WaveContactUniform
import Kpz.Profile.WaveContactProbe
import Kpz.Profile.ScatterShiftMoment

/-!
# Uniform change of the second charge in the strip

The shifted exchange is a similarity preserving the total spin.
This gives the same contraction estimate as a unitary exchange.
Its cost is proportional to the square root of the product of the
number of colours and the logarithm of the width.
-/

noncomputable section

open Matrix Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.RectangleModule

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {t : ℝ} {q : Mat (Fin d)}
  (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d)

include ha in
lemma pairB_covariant : Brackets R.pairZ R.pairB := by
  change Brackets (R.pairA + R.pairB) R.pairB
  rw [add_comm]
  apply product_bracket_left ((R.evaluation ha.le).bracket.extend (siteHom ι ι))
  exact fun i j k l => (aux_site_comm (R.centered k l) (R.centered i j)).symm

include ha in
lemma shift_contraction (hd : 2 ≤ d) (htr : trace q = 0) (hq : trace (qᴴ*q) = d)
    {W V : Mat (ι × ι)} (hw : W * V = 1)
    (hc : Commute (auxHom (ι × ι) (Fin d) V) R.totalSpin) :
    normalizedHS (W * siteHom ι ι (R.action q) * V - siteHom ι ι (R.action q))^2 ≤
      2 * normalizedHS (auxHom (ι × ι) (Fin d) W * flatten R.pairB *
        auxHom (ι × ι) (Fin d) V - flatten R.pairB)^2 := by
  have he : conjugatedBlock W V R.pairZ = R.pairZ := by
    unfold totalSpin at hc
    apply flatten.injective
    rw [conjugatedBlock_flatten,Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc,← map_mul,
      hw,map_one,Matrix.one_mul]
  have hb := R.pairB_covariant ha
  have h := Ward.contraction_sharp ((Cut.Contact.conjugate_covariant hb hw he).sub hb)
    (Ward.paired_hermitian R R ha) hd htr hq
  rw [contract_sub,conjugatedBlock_contract,R.pairB_contract htr,map_sub,
    conjugatedBlock_flatten] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_iff₀ (by nlinarith : 0 < (d:ℝ)^2-1)]
  nlinarith

lemma shiftCharge_resolvent (hd : 2 ≤ d) (htr : trace q = 0)
    (hq : trace (qᴴ*q) = d) (ht : |t| < 1) :
    ∃ Y, (R.totalSpin - (t:ℂ) • 1) * Y = -(t:ℂ) • R.relativeSpin ∧
      normalizedHS (R.shiftCharge ha₀ ha q t)^2 ≤ 2 * normalizedHS Y^2 := by
  let V := R.stripMatrix ha₀ ha (t:ℂ)
  let W := R.stripMatrix ha₀ ha (-(t:ℂ))
  let A := auxHom (ι × ι) (Fin d)
  let Y := A W * flatten R.pairB * A V - flatten R.pairB
  have h : |(t:ℂ).re| < 1 := ht
  have hv := R.exchange_transport ha₀ ha h
  have hc := R.exchange_commutes ha₀ ha h
  rw [← R.stripMatrix_eq ha₀ ha h] at hv hc
  have he : (R.totalSpin - (t:ℂ) • 1) * Y = -(t:ℂ) • R.relativeSpin := by
    apply hv.second_equation hc
    · rw [← map_mul,R.strip_inverse ha₀ ha h,map_one]
    rw [totalSpin,relativeSpin,pairZ,pairY,map_add,map_sub]
    module
  have hc' : normalizedHS (R.shiftCharge ha₀ ha q t)^2 ≤ 2 * normalizedHS Y^2 :=
    R.shift_contraction ha hd htr hq (R.strip_inverse ha₀ ha h) hc
  exact ⟨Y,he,hc'⟩

include ha in
lemma relativeSpin_le (hs : d ≤ s) : ‖R.relativeSpin‖ ≤ 2*(s:ℝ) := by
  refine (R.relativeSpin_norm ha.le).trans ?_
  unfold halfWidth
  linarith only [show (a:ℝ) ≤ s from by exact_mod_cast ha.le.trans hs]

theorem shiftCharge_uniform (hd : 2 ≤ d) (hs : d ≤ s) (htr : trace q = 0)
    (hq : trace (qᴴ*q) = d) (ht : |t| < 1) :
    normalizedHS (R.shiftCharge ha₀ ha q t) ≤
      40 * Real.sqrt (d * Real.log (2*(s:ℝ))) * |t| / (1-|t|) := by
  obtain ⟨Y,he,hc'⟩ := R.shiftCharge_resolvent ha₀ ha hd htr hq ht
  have hs' : 1 ≤ s := by omega
  obtain ⟨hu,hb⟩ := Ward.paired_inverse_uniform R R ha₀ ha hs' le_rfl (Nat.le_succ _)
  have hh := shifted_hs (R.total_hermitian ha.le) (R.total_gap ha₀ ha) hu ht he
  have hr := R.relativeSpin_le ha hs
  have hδ := sub_pos.mpr ht
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs'
  have h₂ : 0 ≤ Real.log (2*(s:ℝ)) := Real.log_nonneg (by linarith)
  have h₃ : 0 < (s:ℝ) := zero_lt_one.trans_le h₁
  refine le_of_sq_le_sq (hc'.trans ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normalizedHS_nonneg _) hh _)
    (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [div_pow,mul_pow,mul_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  change normalizedHS (Ring.inverse R.totalSpin)^2 ≤ _ at hb
  calc
    _ ≤ 2 * ((|t|^2 * (200*d*Real.log (2*s)/(s:ℝ)^2) * (2*(s:ℝ))^2) / (1-|t|)^2) := by
      gcongr
    _ = _ := by field_simp; ring

end Kpz.Profile.Scatter.RectangleModule
