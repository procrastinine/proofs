import Kpz.Headline.TracePhaseBounds

/-!
# A second moment for the translated readout

The factor from the resolvent is integrated against one moment of
the signed density. A coarse dimension bound will only be used in
an interval of radius one inverse lattice scale around zero.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Comparison

open Kpz.Profile.Cut.JointRows


open Correlation Kpz.Transport

variable {M k N e : ℝ} {C : Cutoff}

omit [NeZero (d-1)] in
lemma band_second (hd : 100*(d:ℝ) ≤ M) (hc : Derivatives C) (hk : J.Good k)
    (j : Fin 2) (s : ℝ) :
    Integrable (fun y => displacedBand J C j M s (k,y)^2) (κ k) ∧
    (∫ y, displacedBand J C j M s (k,y)^2 ∂κ k) ≤
      (36000000/M^(1+j.val))^2*(20*d*Dk k^2*(M+|s|)^2) := by
  have hm := wide_lower hd
  have hm' : 0 < M := by linarith
  have hf := (moment hd hc j (p:=0) (by decide)).1
  simp only [pow_zero,mul_one] at hf
  have hg : Measurable (Function.uncurry (fun (y : Y) (z : RowIndex d × ℝ) =>
      J.phase (k,y) (z.1,z.2+s))) :=
    (J.measurable_phase_at k).comp (measurable_fst.prodMk ((row_slide d s).measurable.comp
      measurable_snd))
  obtain ⟨h₁,h₂⟩ := moment hd hc j (p:=1) (by decide)
  simp only [pow_one,show 2+j.val-1 = 1+j.val by omega] at h₁ h₂
  have h₀ : 0 ≤ 20*d*Dk k^2*(M+|s|)^2 := by positivity
  have h := weighted_second (A:=√(20*d*Dk k^2*(M+|s|)^2))
    (μ:=κ k) (Y:=fun r => M+|r.2|) (ν:=rowMeasure d) (b:=Cut.density C j M)
    (hf.mono' (measurable_density _ _ _).aestronglyMeasurable
      (.of_forall fun _ => (Real.norm_eq_abs _).le))
    ((measurable_const (a:=M)).add measurable_snd.abs)
    (fun r => (by linarith : 1 ≤ M).trans (le_add_of_nonneg_right (abs_nonneg _)))
    h₁ (by positivity : 0 < 36000000/M^(1+j.val)) h₂ hg (fun _ _ => J.phase_bound _ _) ?_
  · rw [mul_pow,Real.sq_sqrt h₀] at h
    exact h
  filter_upwards [(row_slide d s).quasiMeasurePreserving.ae hk] with z hz hne
  rw [Real.sq_sqrt h₀]
  refine hz.2.trans ((mul_le_mul_of_nonneg_left (shifted_raw hd s k z
    (density_support (by linarith) hne)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  ring

omit [NeZero d] [NeZero (d-1)] in
lemma wide_scale (hd : 10^250 ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hn : (2*d/e)^80000 ≤ N) : 100*(d:ℝ) ≤ e*N := by
  rw [← div_le_iff₀' he]
  have hd' : 50 ≤ (d:ℝ) := le_trans (by norm_num) (large hd)
  have hb : 50 ≤ 2*d/e := by rw [le_div_iff₀ he]; linarith
  calc
    _ = 50*(2*d/e) := by ring
    _ ≤ (2*d/e)^2 := by rw [sq]; gcongr
    _ ≤ (2*d/e)^80000 := pow_le_pow_right₀ (base hd he he') (by decide)
    _ ≤ N := hn

namespace Slice

def readout (s : Slice e) (J : JointRows hS q Q κ) (C : Cutoff) (N : ℝ) :=
  read J C N s.ε s.x s.t s.b

def penalty (s : Slice e) (d : ℕ) :=
  360000000*d*(s.ε+|s.b|)^2*(|s.x|+|s.t|/s.ε)

variable (s : Slice e)

omit [IsMarkovKernel κ] [NeZero (d-1)] in
lemma measurable_readout (J : JointRows hS q Q κ) (C : Cutoff) (N : ℝ) :
    Measurable (s.readout J C N) :=
  ((measurable_displacedBand J C _ _ _).const_mul _).add
    ((measurable_displacedBand J C _ _ _).const_mul _)

lemma penalty_nonneg (d : ℕ) : 0 ≤ s.penalty d := by
  have := s.positive
  unfold penalty
  positivity

omit [NeZero d] [NeZero (d-1)] in
lemma wide (hd : 10^250 ≤ d) (he : 0 < e) (hn : (2*d/e)^80000 ≤ N) :
    100*(d:ℝ) ≤ s.ε*N := by
  have ht : e ≤ 1 := by linarith [s.lower,s.upper]
  exact (wide_scale hd he ht hn).trans
    (mul_le_mul_of_nonneg_right s.lower (zero_le_one.trans (scale hd he ht hn)))

def variance (s : Slice e) (d : ℕ) :=
  2*(36000000:ℝ)^2*20*d*((s.ε+|s.b|)/s.ε)^2*(s.x^2+(s.t/s.ε)^2)

omit [NeZero (d-1)] in
lemma second (hn : 0 < N) (hd : 100*(d:ℝ) ≤ s.ε*N)
    (hc : Derivatives C) (hk : J.Good k) :
    Integrable (fun y => s.readout J C N (k,y)^2) (κ k) ∧
    (∫ y, s.readout J C N (k,y)^2 ∂κ k) ≤ s.variance d * N^4 * Dk k^2 := by
  obtain ⟨h₀,h₀'⟩ := band_second hd hc hk 0 (N*s.b)
  obtain ⟨h₁,h₁'⟩ := band_second hd hc hk 1 (N*s.b)
  have hi := h₀.const_mul ((s.x*N^2)^2)
  have hj := h₁.const_mul ((s.t*N^3)^2)
  have ht (y : Y) : s.readout J C N (k,y)^2 ≤
      2*((s.x*N^2)^2*displacedBand J C 0 (s.ε*N) (N*s.b) (k,y)^2 +
         (s.t*N^3)^2*displacedBand J C 1 (s.ε*N) (N*s.b) (k,y)^2) := by
    unfold readout read
    nlinarith only [sq_nonneg (s.x*N^2*displacedBand J C 0 (s.ε*N) (N*s.b) (k,y) -
      s.t*N^3*displacedBand J C 1 (s.ε*N) (N*s.b) (k,y))]
  refine ⟨?_,?_⟩
  · refine ((hi.add hj).const_mul 2).mono'
      (((s.measurable_readout J C N).comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ht y
  apply le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hi.add hj).const_mul 2) ?_)
  · rw [integral_const_mul,integral_add' hi hj,integral_const_mul,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left h₀' (sq_nonneg _))
      (mul_le_mul_of_nonneg_left h₁' (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [variance,abs_mul,abs_of_pos hn]
    simp only [Fin.val_zero,Fin.val_one,add_zero,show 1+1=(2:ℕ) by decide,pow_one]
    have := s.positive
    field_simp
  exact .of_forall ht

end Slice
end Comparison
end Kpz.Headline.Static
