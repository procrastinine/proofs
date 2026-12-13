import Kpz.Profile.WaveContactLag

/-!
# Decay for a difference of paired cuts

Near the upper edge of the strip the available pole separation is
proportional to the remaining distance to the edge. The ratio of
the two shifts absorbs precisely this factor. The polynomial loss
depends only on the width.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace Angle

private lemma degree_bound {d s : ℕ} [NeZero d] (hs : d ≤ s) :
    let m := mixedDegree d s
    (↑(m+m+(m+m)):ℝ)+1 ≤ 512*(s:ℝ)^4 := by
  intro m
  have hs' : 1 ≤ s := (NeZero.one_le : 1 ≤ d).trans hs
  have hm : m ≤ 96*s^4 := by
    apply (mixedDegree_le d s hs').trans
    calc
      _ ≤ (96*s)*s*s^2 := by
        have h : 64+32*d ≤ 96*s := by omega
        gcongr
      _ = 96*s^4 := by ring
  have hm' : m+m+(m+m)+1 ≤ 512*s^4 := by
    have : 1 ≤ s^4 := one_le_pow₀ hs'
    omega
  exact_mod_cast hm'

lemma coefficient_bound {d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s) :
    let m := mixedDegree d s
    9504*(s:ℝ)^5*((↑(m+m+(m+m)):ℝ)+1)^7 ≤ (2*(s:ℝ))^55 := by
  intro m
  let : NeZero d := ⟨by omega⟩
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hd.trans hs
  calc
    _ ≤ 9504*(s:ℝ)^5 * (512*(s:ℝ)^4)^7 := by
      have hb := degree_bound hs
      gcongr
    _ ≤ (2:ℝ)^55 * ((s:ℝ)^33 * 2^22) := by
      rw [mul_pow,← pow_mul]
      have h : (9504:ℝ)*512^7 ≤ 2^55*2^22 := by norm_num
      convert mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (s:ℝ)^33) using 1 <;> ring
    _ ≤ 2^55 * ((s:ℝ)^33 * (s:ℝ)^22) := by gcongr
    _ = _ := by rw [← pow_add,mul_pow]

end Angle

namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ]


open Smear

include A in
lemma stripVector_kernel (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (u a ε : ℝ) (he : 0 < ε) (ha : |a| < 1)
    (hs : ε ≤ (1-|a|)/2) :
    LocalRatio (Ioo (-1) 1) ε (mixedDegree d (i.2+1))
      (fun t => ⟪stripVector Q i u a,stripVector Q i u t⟫_ℂ) := by
  let R := exteriorRectangle (row_height i) (i.2+1)
  refine (R.crossingTrace_ratio (Nat.succ_pos _) (row_height_lt i)
    (u := u) (v := u) he (Or.inr hs) ha Q).congr ?_
  intro t ht
  dsimp only
  rw [stripVector_eq _ _ _ _ ha,stripVector_eq _ _ _ _ (abs_lt.mpr ht)]
  exact (A.mixed_trace hJ hq i u u ha (abs_lt.mpr ht)).symm

include A in
theorem lag_late (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (hs : d ≤ i.2+1) (u x y : ℝ) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y < 1) (l : ℕ) :
    let z := cutDifference Q i u x y (by rw [abs_of_nonneg hx]; exact (hxy.trans hy).le)
      (by rw [abs_of_nonneg (hx.trans hxy.le)]; exact hy.le)
    let s := (i.2:ℝ)+1
    ‖⟪z,averaged z l⟫_ℂ‖ ≤ ‖z‖*Angle.ratio x y*(2*s)^55*exp (-(l:ℝ)*(1/20096)/(s+|u|)^2) := by
  intro z s
  let ε := (1-x)/4
  let δ := exp (-(l:ℝ)*(1/20096)/(s+|u|)^2)
  let m := mixedDegree d (i.2+1)
  have hX : x ∈ Ico (0:ℝ) 1 := ⟨hx,hxy.trans hy⟩
  have hY : y ∈ Ico (0:ℝ) 1 := ⟨hx.trans hxy.le,hy⟩
  have he : 0 < ε := by unfold ε; linarith
  have heu : ε ≤ 1 := by unfold ε; linarith
  have hw : Scatter.window (m+m+(m+m)) ε ≤ ε := div_le_self he.le (by
    have : (0:ℝ) ≤ ↑(m+m+(m+m)) := by positivity
    linarith)
  have hw' : x+2*Scatter.window (m+m+(m+m)) ε < 1 := by dsimp [ε] at *; linarith
  have hk (a : ℝ) (ha : a ∈ Icc x (x+Scatter.window (m+m+(m+m)) ε)) :
      LocalRatio (Ioo (-1) 1) ε m
        (fun t => ⟪stripVector Q i u a,stripVector Q i u t⟫_ℂ) := by
    refine A.stripVector_kernel hJ hq i u a ε he ?_ ?_
    · rw [abs_of_nonneg (hx.trans ha.1)]
      linarith [ha.2]
    rw [abs_of_nonneg (hx.trans ha.1)]
    have : a ≤ x+ε := ha.2.trans (by gcongr)
    unfold ε at *
    linarith
  have hz : z ∈ HL (Iic 0) := Submodule.sub_mem _ (bn_mem _ 0) (bn_mem _ 0)
  have hd : 0 < δ := exp_pos _
  have hd' : δ ≤ 1 := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (by positivity)) (by positivity))
  have hd2 : δ^2 = exp (-(l:ℝ)/(10048*(s+|u|)^2)) := by
    unfold δ
    rw [← exp_nat_mul]
    congr 1
    push_cast
    rw [← div_div]
    ring
  have hf (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖⟪averaged z l,stripVector Q i u t⟫_ℂ‖ ≤ ‖z‖*(4*s^5)*δ^2 := by
    rw [hd2]
    exact J.lag_stripVector i hs u t ht l hz
  have hl := LocalRatio.kernel_increment he heu (J.stripVector_norm i hs u)
    hk hX hw' hY hxy hd hd' (averaged_norm z l) hf
  rw [stripVector_eq _ _ _ _ (interior_parameter hX),
    stripVector_eq _ _ _ _ (interior_parameter hY)] at hl
  rw [← inner_conj_symm,Complex.norm_conj]
  have hr : (y-x)/ε ≤ 8*Angle.ratio x y := by
    rw [Angle.ratio,← mul_div_assoc,div_le_div_iff₀ he (by linarith : 0 < 2-x-y)]
    unfold ε
    nlinarith [sq_nonneg (y-x)]
  have hp := Angle.coefficient_bound S.two_le hs
  rw [Nat.cast_succ] at hp
  have hr' := Angle.ratio_pos hxy hy
  refine hl.trans ?_
  calc
    _ = ‖z‖*((y-x)/ε)*(1188*s^5*((↑(m+m+(m+m)):ℝ)+1)^7)*δ := by dsimp [m,s]; ring
    _ ≤ ‖z‖*(8*Angle.ratio x y)*(1188*s^5*((↑(m+m+(m+m)):ℝ)+1)^7)*δ := by gcongr
    _ = ‖z‖*Angle.ratio x y*(9504*s^5*((↑(m+m+(m+m)):ℝ)+1)^7)*δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (mul_nonneg (norm_nonneg _) hr'.le)) hd.le

end Continuation
end JointRows
end Kpz.Profile.Cut
