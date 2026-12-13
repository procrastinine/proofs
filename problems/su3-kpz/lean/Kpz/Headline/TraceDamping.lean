import Kpz.Headline.TraceGreenVariation
import Kpz.Headline.TraceDisplacedDensity

/-!
# The cost of moving a row away from the centre

The density contributes one inverse dimension at each height. After
summation over the heights, the only remaining dimension factor is
the one in the single-row loss. On wide rows the height is at most
the width, which controls the spectral denominator directly.
-/

noncomputable section

open Real Set Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace Kpz.Headline.Static.Comparison

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.Scatter.RectangleModule Kpz.LaxFamily Kpz.Transport
open Correlation

variable {M k : ℝ} {C : Cutoff} {d : ℕ} [NeZero d]

lemma wide_lower (hd : 100*(d:ℝ) ≤ M) : 100 ≤ M := by
  have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.one_le
  linarith

omit [NeZero d] in
private lemma decay (hd : 100*(d:ℝ) ≤ M) (hm : 100 ≤ M) (hc : Derivatives C)
    (j : Fin 2) (z : RowIndex d × ℝ) :
    |Cut.density C j M z| ≤ 3000000/((d:ℝ)*(M+|z.2|)^(4+j.val)) :=
  Green.weight hd hm (Nat.succ_pos _) (row_height z.1) hc j _ _

lemma moment (hd : 100*(d:ℝ) ≤ M) (hc : Derivatives C) (j : Fin 2)
    {p : ℕ} (hp : p ≤ 2) :
    Integrable (fun z => |Cut.density C j M z| * (M+|z.2|)^p) (rowMeasure d) ∧
    (∫ z, |Cut.density C j M z| * (M+|z.2|)^p ∂rowMeasure d) ≤
      36000000/M^(2+j.val-p) := by
  have hm := wide_lower hd
  have hm' : 0 < M := by linarith
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hf : Measurable (fun z : RowIndex d × ℝ =>
      |Cut.density C j M z| * (M+|z.2|)^p) :=
    (measurable_density _ _ _).abs.mul ((measurable_const.add measurable_snd.abs).pow_const _)
  have h := support_bound (M:=M) (by linarith) hm'
    (by positivity : 0 ≤ 3000000/((d:ℝ)*M^(2+j.val-p))) hf (fun z hz => ?_) (fun z => ?_)
  · refine ⟨h.1, (integral_mono h.1 h.1.abs (fun z => le_abs_self _)).trans
      (h.2.trans ?_)⟩
    calc
      _ ≤ 3*d*M*(3000000/((d:ℝ)*M^(2+j.val-p))*(4/M)) := by
        gcongr
        exact pi_lt_four.le
      _ = _ := by field_simp; ring
  · have hz' : Cut.density C j M z = 0 := by
      by_contra hn
      exact hz (density_support (by linarith) hn)
    rw [hz',abs_zero,zero_mul]
  let L := M+|z.2|
  have hL : 0 < L := by unfold L; positivity
  have hL' : M ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hL.le _))]
  apply (mul_le_mul_of_nonneg_right (decay hd hm hc j z) (pow_nonneg hL.le p)).trans
  change 3000000/((d:ℝ)*L^(4+j.val))*L^p ≤ 3000000/((d:ℝ)*M^(2+j.val-p))*(1/L^2)
  calc
    _ = 3000000/((d:ℝ)*L^(2+j.val-p))*(1/L^2) := by
      rw [pow_sub₀ _ hL.ne' (by omega),pow_add,pow_add]
      field_simp
    _ ≤ _ := by gcongr

omit [NeZero d] in
private lemma core (hm : 0 < M) {u s x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 21/10*M) (hy' : y ≤ 21/10*M) (k : ℝ) :
    (d:ℝ)/2*x^2*((u+s)^2+y^2)*Dk k^2 ≤
      10*d*Dk k^2*(M+|s|)^2*(M+|u|)^2 := by
  have h₁ : (u+s)^2+y^2 ≤ (21/10*(M+|u+s|))^2 := by
    have h := pow_le_pow_left₀ hy hy' 2
    have hh := mul_nonneg hm.le (abs_nonneg (u+s))
    rw [←sq_abs (u+s)]
    linarith only [h,hh,sq_nonneg |u+s|]
  have h₂ : M*(M+|u+s|) ≤ (M+|s|)*(M+|u|) := by
    linarith only [mul_le_mul_of_nonneg_left (abs_add_le u s) hm.le,
      mul_nonneg (abs_nonneg s) (abs_nonneg u)]
  calc
    _ ≤ (d:ℝ)/2*(21/10*M)^2*(21/10*(M+|u+s|))^2*Dk k^2 := by gcongr
    _ = (21/10)^4/2*d*Dk k^2*(M*(M+|u+s|))^2 := by ring
    _ ≤ 10*d*Dk k^2*((M+|s|)*(M+|u|))^2 := by gcongr; norm_num
    _ = _ := by ring

lemma shifted_raw (hd : 100*(d:ℝ) ≤ M) (s k : ℝ) (z : RowIndex d × ℝ)
    (hs : (z.1.2:ℝ)+1 ∈ Icc (M-1) (2*M+1)) :
    rawLoss k (z.1,z.2+s) ≤
      10*d*Dk k^2*(M+|s|)^2*(M+|z.2|)^2 := by
  have hm := wide_lower hd
  have ha : ((z.1.1.val+1:ℕ):ℝ) ≤ d := by exact_mod_cast row_height z.1
  unfold rawLoss halfWidth
  dsimp only
  refine core (by linarith) (by positivity) (by positivity) ?_ ?_ _
  · push_cast
    linarith [hs.2]
  push_cast at ha ⊢
  linarith [hs.2]


variable {Y : Type*} [MeasurableSpace Y]
  {Q q : Matrix (Fin d) (Fin d) ℂ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}

omit [IsMarkovKernel κ] in
lemma displacedDamping_nonneg (J : JointRows hS q Q κ) (C : Cutoff)
    (j : Fin 2) (M s : ℝ) (p : ℝ × Y) :
    0 ≤ displacedDamping J C j M s p :=
  integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (J.loss_nonneg _ _))

theorem damping (hd : 100*(d:ℝ) ≤ M) (hc : Derivatives C)
    (hk : J.Good k) (j : Fin 2) (s : ℝ) :
    Integrable (fun y => displacedDamping J C j M s (k,y)) (κ k) ∧
    (∫ y, displacedDamping J C j M s (k,y) ∂κ k) ≤
      360000000*d*Dk k^2*(M+|s|)^2/M^j.val := by
  have hm := wide_lower hd
  have hf := (moment hd hc j (p:=0) (by decide)).1
  simp only [pow_zero,mul_one] at hf
  have hg : Measurable (Function.uncurry (fun (y : Y) (z : RowIndex d × ℝ) =>
      J.loss (k,y) (z.1,z.2+s))) :=
    (J.measurable_loss_at k).comp (measurable_fst.prodMk ((row_slide d s).measurable.comp
      measurable_snd))
  obtain ⟨hi,he,hu⟩ := weighted_mean (μ:=κ k) hf hg (fun _ _ => J.loss_bound _ _)
  obtain ⟨h₁,h₂⟩ := moment hd hc j (p:=2) le_rfl
  rw [show 2+j.val-2 = j.val by omega] at h₂
  let A := 10*d*Dk k^2*(M+|s|)^2
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨hi,he.le.trans ?_⟩
  have h := integral_mono_ae hu (h₁.const_mul A) ?_
  · refine h.trans ?_
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left h₂ hA).trans_eq
    unfold A
    ring
  filter_upwards [(row_slide d s).quasiMeasurePreserving.ae hk] with z hz
  by_cases hh : Cut.density C j M z = 0
  · rw [hh,abs_zero,zero_mul,zero_mul,mul_zero]
  rw [mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hz.1.trans (shifted_raw hd s k z
    (density_support (by linarith) hh))) (abs_nonneg _)

theorem displaced_mean_loss {B ε N : ℝ}
    (hd : 100*(d:ℝ) ≤ ε*N) (hc : Derivatives C)
    (hw : Cell.Window C d B ε N) (hk : J.Good k) (x t b : ℝ) :
    Integrable (fun y => displacedLoss J C ε N x t b (k,y)) (κ k) ∧
    (∫ y, displacedLoss J C ε N x t b (k,y) ∂κ k) ≤
      360000000*d*Dk k^2*N^4*(ε+|b|)^2*(|x|+|t|/ε) := by
  have hn := hw.scale.le
  have hi := (damping hd hc hk 0 (N*b)).1.const_mul (|x| * N^2)
  have hj := (damping hd hc hk 1 (N*b)).1.const_mul (|t| * N^3)
  have h := fun y => displacedLoss_le J hw x t b (k,y)
  have hu : Integrable (fun y => displacedLoss J C ε N x t b (k,y)) (κ k) := by
    refine (hi.add hj).mono'
      ((measurable_displacedLoss J C ε N x t b).comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (displacedLoss_nonneg _ _ _ _ _ _ _ _)]
    exact h y
  refine ⟨hu,(integral_mono hu (hi.add hj) h).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  have ha := mul_le_mul_of_nonneg_left (damping hd hc hk 0 (N*b)).2
    (by positivity : 0 ≤ |x| * N^2)
  have hb := mul_le_mul_of_nonneg_left (damping hd hc hk 1 (N*b)).2
    (by positivity : 0 ≤ |t| * N^3)
  apply (add_le_add ha hb).trans_eq
  rw [abs_mul,abs_of_nonneg hn]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,div_one]
  have := hw.scale
  have := hw.positive
  field_simp

end Kpz.Headline.Static.Comparison
