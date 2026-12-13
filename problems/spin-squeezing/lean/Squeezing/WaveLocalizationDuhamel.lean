module

public import Squeezing.WaveLocalizationOperator
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Transport of a spatial weight under a bounded propagator
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset

open NormedSpace
variable {ι : Type*} [Fintype ι] {A W : Operator ι} {t G ε : ℝ}

def wave (A : Operator ι) (t : ℝ) := exp (t • A)

theorem wave_zero (A : Operator ι) : wave A 0 = 1 := by
  rw [wave,zero_smul ℝ A,exp_zero]

theorem wave_adjoint (A : Operator ι) (t : ℝ) :
    wave (ContinuousLinearMap.adjoint A) t = ContinuousLinearMap.adjoint (wave A t) := by
  rw [←ContinuousLinearMap.star_eq_adjoint,←ContinuousLinearMap.star_eq_adjoint,
    wave,wave,star_exp,star_smul,star_trivial t]

theorem wave_continuous (A : Operator ι) : Continuous (wave A) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const A t).continuousAt

theorem bridge (A W : Operator ι) (t s : ℝ) :
    HasDerivAt (fun u => wave A (t-u)*W*wave A u)
      (wave A (t-s)*(W*A-A*W)*wave A s) s := by
  have hh : HasDerivAt (fun u => wave A (t-u)) (-(wave A (t-s)*A)) s := by
    have hh := (hasDerivAt_exp_smul_const A (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    rw [neg_one_smul] at hh
    exact hh
  have hv := (hh.mul_const W).mul (hasDerivAt_exp_smul_const' A s)
  change HasDerivAt (fun u => wave A (t-u)*W*wave A u)
    (-(wave A (t-s)*A)*W*wave A s + wave A (t-s)*W*(A*wave A s)) s at hv
  convert hv using 1
  rw [neg_mul (wave A (t-s)*A) W,neg_mul (wave A (t-s)*A*W) _]
  simp only [mul_sub,sub_mul,mul_assoc]
  abel

theorem duhamel (h : ∀ u ∈ Set.Icc 0 t, ‖wave A u‖ ≤ G) (hG : 0 ≤ G)
    (hw : ∀ v, ‖(W*A-A*W) v‖ ≤ ε*‖W v‖) (hε : 0 ≤ ε)
    {s M : ℝ} (hs : s ∈ Set.Icc 0 t) (v : Vectors ι)
    (hm : ∀ u ∈ Set.Icc 0 s, ‖W (wave A u v)‖ ≤ M) :
    ‖W (wave A s v) - wave A s (W v)‖ ≤ G * (ε * M) * s := by
  let ev := ContinuousLinearMap.apply ℝ (Vectors ι) v
  let f (u : ℝ) := ev (wave A (s-u)*W*wave A u)
  let d (u : ℝ) := ev (wave A (s-u)*(W*A-A*W)*wave A u)
  have hd (u) : HasDerivAt f (d u) u :=
    ev.hasFDerivAt.comp_hasDerivAt u (bridge A W s u)
  have hb (u) (hu : u ∈ Set.Ico 0 s) : ‖d u‖ ≤ G * (ε * M) := by
    have hl : s-u ∈ Set.Icc 0 t :=
      ⟨sub_nonneg.mpr hu.2.le,(sub_le_self _ hu.1).trans hs.2⟩
    apply ((wave A (s-u)).le_opNorm ((W*A-A*W) (wave A u v))).trans
    exact mul_le_mul (h _ hl) ((hw _).trans (mul_le_mul_of_nonneg_left
      (hm u ⟨hu.1,hu.2.le⟩) hε)) (norm_nonneg _) hG
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=0) (b:=s) (f:=f) (f':=d) (fun u _ => (hd u).hasDerivWithinAt)
    hb s (Set.right_mem_Icc.mpr hs.1)
  simp only [f,sub_self,sub_zero,wave_zero,one_mul,mul_one] at hh
  exact hh

/-- If the commutator is small on the time interval, the largest
weighted norm on that interval is controlled by its initial value. -/
theorem transport (ht : 0 ≤ t) (h : ∀ u ∈ Set.Icc 0 t, ‖wave A u‖ ≤ G)
    (hG : 0 ≤ G) (hw : ∀ v, ‖(W*A-A*W) v‖ ≤ ε*‖W v‖)
    (hε : 0 ≤ ε) (hb : t*G*ε ≤ 1/2) (v : Vectors ι) :
    ‖W (wave A t v)‖ ≤ 2*G*‖W v‖ := by
  let f := fun u => ‖W (wave A u v)‖
  have hc : Continuous f := (W.continuous.comp
    ((wave_continuous A).clm_apply continuous_const)).norm
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) hc.continuousOn
  have hh := duhamel h hG hw hε hs v
    (M:=f s) (fun u hu => hm (show u ∈ Set.Icc 0 t from ⟨hu.1,hu.2.trans hs.2⟩))
  have he := ((wave A s).le_opNorm (W v)).trans
    (mul_le_mul_of_nonneg_right (h s hs) (norm_nonneg _))
  have hx : s*G*ε ≤ 1/2 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs.2 hG) hε).trans hb
  apply le_trans (hm (Set.right_mem_Icc.mpr ht))
  have hn : 0 ≤ f s := norm_nonneg _
  have hj := norm_sub_norm_le (W (wave A s v)) (wave A s (W v))
  change ‖W (wave A s v)‖ ≤ _
  unfold f at hh hn
  linarith only [hh,he,hj,mul_le_mul_of_nonneg_right hx hn]

end Squeezing.WaveLocalization
