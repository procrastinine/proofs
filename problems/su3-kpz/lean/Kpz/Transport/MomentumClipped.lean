import Kpz.Transport.MomentumDichotomy
import Kpz.Transport.ClippedCurrent

/-! Constant-level bounds on the truncated inverse-frequency integral, at all momenta. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Kpz.Transport

open Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- The clipped inverse-frequency integral for the concrete current, including the threshold. -/
theorem momentum_clipped_lower (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {h k : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hrange : (2*Dk k)^((3:ℝ)/2) ≤ h) :
    csharp d / h^((1:ℝ)/3) ≤ clippedCurrent (Ik q k) h := by
  let x := h^((1:ℝ)/3)
  have hx : 0 < x := Real.rpow_pos_of_pos hh _
  have hx1 : x ≤ 1 := Real.rpow_le_one hh.le hh1 (by norm_num)
  have hcube : x^3 = h := by dsimp [x]; rw [← Real.rpow_mul_natCast hh.le]; norm_num
  have hb := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Dk_nonneg k)
  have hbx : sqrt (2*Dk k) ≤ x := by
    apply (pow_le_pow_iff_left₀ (sqrt_nonneg _) hx.le (n:=3) (by decide)).mp
    rw [hcube, sqrt_eq_rpow, ← Real.rpow_mul_natCast hb]
    convert hrange using 2 <;> norm_num
  have hd' : Dk k ≤ 1/2 := by
    have h := pow_le_pow_left₀ (sqrt_nonneg _) (hbx.trans hx1) 2
    rw [sq_sqrt hb] at h; linarith
  have hm : psi (Ik q k) h / h ≤ clippedCurrent (Ik q k) h := mass_div_le_clippedCurrent _ hh
  have hr : rbar (Ik q k) h ≤ clippedCurrent (Ik q k) h := tail_le_clippedCurrent _ hh
  have hR : 0 ≤ rbar (Ik q k) h := integral_nonneg fun ω => inv_nonneg.mpr (abs_nonneg ω)
  change csharp d / x ≤ _
  by_cases hs : csharp d * x^2 ≤ psi (Ik q k) h
  · apply le_trans _ hm
    rw [div_le_div_iff₀ hx hh]
    calc csharp d * h = (csharp d*x^2)*x := by rw [← hcube]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hs hx.le
  have hxx : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ hx.le hx1 2
  have hsmall : psi (Ik q k) h ≤ 2 * csharp d := by
    nlinarith [mul_le_mul_of_nonneg_left hxx (csharp_pos d).le, csharp_pos d, lt_of_not_ge hs]
  have hroot : sqrt (psi (Ik q k) h) ≤ x := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hx.le, (le_of_not_ge hs).trans (mul_le_of_le_one_left (sq_nonneg x) (csharp_le_one d))⟩
  apply le_trans _ hr
  rw [div_le_iff₀ hx]
  rcases momentum_dichotomy hd hH h0 htr hh hd' hsmall with H | H
  · have hf : csharp d * (4*((d:ℝ)+1)) ≤ 1 := by
      unfold csharp; field_simp; nlinarith [sq_nonneg (d:ℝ), Nat.cast_nonneg (α:=ℝ) d]
    have h := mul_le_mul_of_nonneg_left H (csharp_pos d).le
    have hbR := mul_le_mul_of_nonneg_right hbx hR
    have h' := mul_le_mul_of_nonneg_right hf (mul_nonneg (sqrt_nonneg (2*Dk k)) hR)
    nlinarith only [h,hbR,h']
  · exact H.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hroot hR)

/-- Ward identity with the clipped kernel, in the equivalent charge-measure formulation. -/
theorem momentum_clipped_charge (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {h k : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hrange : (2*Dk k)^((3:ℝ)/2) ≤ h) :
    Dk k^2 * (csharp d / h^((1:ℝ)/3)) ≤ ∫ ω, min (ω^2 / h) |ω| ∂(Sk q k) := by
  have hcl := momentum_clipped_lower hd hH h0 htr hh hh1 hrange
  apply le_trans (mul_le_mul_of_nonneg_left hcl (sq_nonneg _))
  apply le_of_eq
  have hw := Sk_ward hH h0 htr k
  have he : ∫ ω, clippedInv h ω ∂((Sk q k).withDensity (fun ω => ENNReal.ofReal (ω^2))) =
      ∫ ω, min (ω^2/h) |ω| ∂(Sk q k) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable fun ω : ℝ => ENNReal.ofReal (ω^2) by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae (ae_of_all _ fun ω => ?_)
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, clippedInv]
    rcases le_total |ω| h with H | H
    · rw [max_eq_left H, min_eq_left, ← div_eq_mul_inv]
      rw [div_le_iff₀ hh, ← sq_abs]; nlinarith [mul_le_mul_of_nonneg_right H (abs_nonneg ω)]
    · have hw : 0 < |ω| := hh.trans_le H
      rw [max_eq_right H, min_eq_right, ← div_eq_mul_inv, div_eq_iff hw.ne', ← sq_abs]; ring
      rw [le_div_iff₀ hh, ← sq_abs]; nlinarith [mul_le_mul_of_nonneg_right H (abs_nonneg ω)]
  rw [hw, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at he
  exact he

end Kpz.Transport
