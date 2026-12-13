module

public import Quench.Protocol.Pointwise

/-!
# Complex displacement of all gaps

For nearby separated configurations, the complex line from one
gap vector to the other stays inside the admissible region on a
large disc. Cauchy's estimate turns the uniform trace bound into
a common modulus at every separated word.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Metric

theorem cauchy_segment {f : ℂ → ℂ} {M R : ℝ} (hr : 0 < R)
    (hd : Differentiable ℂ f) (hb : ∀ z : ℂ, ‖z‖ ≤ R+1 → ‖f z‖ ≤ M) :
    ‖f 1 - f 0‖ ≤ M/R := by
  have hu (w : ℂ) (hw : w ∈ closedBall (0:ℂ) 1) : ‖deriv f w‖ ≤ M/R := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd.diffContOnCl
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hw
    rw [mem_sphere,dist_eq_norm] at hz
    exact hb _ ((norm_le_norm_sub_add z w).trans (add_le_add hz.le hw))
  simpa using (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => hd w) hu (x := 0) (y := 1) (by simp) (by simp)

variable {n : ℕ} {x y : Angles n}

def gapLine (x y : Angles n) (z : ℂ) (j : Fin n) :=
  (circularGap x j : ℂ) + z * ((circularGap y j - circularGap x j : ℝ) : ℂ)

theorem gapLine_zero (x y : Angles n) :
    gapLine x y 0 = (fun j => (circularGap x j:ℂ)) := by ext; simp [gapLine]

theorem gapLine_one (x y : Angles n) :
    gapLine x y 1 = (fun j => (circularGap y j:ℂ)) := by ext; simp [gapLine]

theorem gapLine_sum (x y : Angles n) (z : ℂ) (hn : n ≠ 0) :
    ∑ j, (gapLine x y z j).re = 1 := by
  simp only [gapLine,add_re,ofReal_re,mul_re,ofReal_im,mul_zero,sub_zero,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_sub_distrib,circularGap_sum _ hn,sub_self,add_zero]

theorem Ordered.gapLine (ho : Ordered x) (R : ℝ) :
    ∀ᶠ y in 𝓝 x, Ordered y ∧
      ∀ z : ℂ, ‖z‖ ≤ R+1 → ∀ j, gaps n x j/2 ≤ (gapLine x y z j).re := by
  have hu : ∀ᶠ y in 𝓝 x, ∀ j, (R+1)*|circularGap y j - circularGap x j| < gaps n x j/2 := by
    apply eventually_all.mpr
    intro j
    have hc : Continuous (fun y => (R+1)*|circularGap y j - circularGap x j|) := by
      have h := continuous_circularGap n
      fun_prop
    exact (hc.tendsto x).eventually_lt_const (by simpa using half_pos (ho.gaps_pos j))
  filter_upwards [(isOpen_ordered n).mem_nhds ho,hu] with y hy hv
  refine ⟨hy,fun z hz j => ?_⟩
  have ha := mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hz)
    (abs_nonneg (circularGap y j - circularGap x j))
  rw [← abs_mul] at ha
  have hh := (abs_lt.mp (ha.trans_lt (hv j))).1
  simp only [Quench.Protocol.gapLine,add_re,ofReal_re,mul_re,ofReal_im,mul_zero,sub_zero]
  linarith [ho.circularGap_ge j]

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {ρ : Density H} {X : κ → H →ₗ[ℂ] H} {C b R : ℝ}

theorem ThermalFields.perturbation (h : ThermalFields ρ X C b)
    (l : Fin n → κ) (ho : Ordered x) (hy : Ordered y) (hr : 0 < R)
    (hg : ∀ z : ℂ, ‖z‖ ≤ R+1 → ∀ j, gaps n x j/2 ≤ (gapLine x y z j).re) :
    ‖records ρ X n l y - records ρ X n l x‖ ≤
      (C*4^b)^n * gapProduct b (finRotate n) x / R := by
  have hd := wordTrace_entire ρ X l (gapLine x y) (by intro j; unfold gapLine; fun_prop)
  have hh := cauchy_segment hr hd (fun z hz =>
    h.complex_bound l ho _ (gapLine_sum x y z) (hg z hz))
  simpa only [gapLine_one,gapLine_zero,records,ite_eq_left ho,ite_eq_left hy] using hh

end Quench.Protocol
end
