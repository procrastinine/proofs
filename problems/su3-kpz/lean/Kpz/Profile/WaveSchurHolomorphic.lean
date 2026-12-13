module

public import Kpz.Profile.WaveSchurLocally
public import Kpz.Profile.WaveSchurLaw

/-!
# The scalar kernel on the punctured complex plane
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Kpz.Profile.Schur.ComplexKernel

open Axis

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L)


def M (b : ℝ → ℕ → ℝ) (L : ℝ) (p : ℂ × ℂ) :=
  kernel (b L) L (scale b L) p.1 p.2

lemma smooth_pair (a : ℕ → ℝ) (L c : ℝ) {z : ℂ} (hz : z ≠ 0) (i : ℕ) :
    ContDiffAt ℂ 2 (fun w => pair a L c w i) z := by
  induction i with
  | zero =>
    simp only [pair,weight]
    fun_prop (disch:=assumption)
  | succ n ih =>
    simp only [pair]
    have hf := ih.fst
    have hg := ih.snd
    fun_prop (disch:=assumption)

lemma smooth_term (a : ℕ → ℝ) (L c : ℝ) (i : ℕ) {p : ℂ × ℂ} (hp : p ∈ domain) :
    ContDiffAt ℂ 2 (fun q : ℂ × ℂ => term a L c q.1 q.2 i) p := by
  have h₁ := (smooth_pair a L c hp.1 i).comp p (contDiffAt_fst (𝕜:=ℂ))
  have h₂ := (smooth_pair a L c hp.2 i).comp p (contDiffAt_snd (𝕜:=ℂ))
  exact ((contDiffAt_const.mul h₁.fst).mul h₂.fst).add ((contDiffAt_const.mul h₁.snd).mul h₂.snd)

lemma symmetric (b : ℝ → ℕ → ℝ) (L : ℝ) (z w : ℂ) : M b L (z,w) = M b L (w,z) := by
  unfold M kernel
  apply tsum_congr
  intro n
  simp only [term]
  ring

include h hL

lemma two_derivatives {p : ℂ × ℂ} (hp : p ∈ domain) :
    DifferentiableAt ℂ (M b L) p ∧ DifferentiableAt ℂ (fderiv ℂ (M b L)) p := by
  obtain ⟨R,hR,r,hr,hs⟩ := annular hp
  let A := |scale b L| * Real.exp (L*R^2) * R
  let T := (R+1) * Real.exp (2*L)
  apply smooth_sum (p:=p) (F:=fun n q => term (b L) L (scale b L) q.1 q.2 n)
    hr ((Real.summable_pow_div_factorial (2*L*T^2)).mul_right (2*A^2))
  · exact fun i _ hy => smooth_term _ _ _ i (hs hy).1
  · exact fun i _ hy => h.term_bound hL hR _ (hs hy).2.1 (hs hy).2.2 i

lemma smooth_at {p : ℂ × ℂ} (hp : p ∈ domain) : DifferentiableAt ℂ (M b L) p :=
  (two_derivatives h hL hp).1

theorem smooth : DifferentiableOn ℂ (M b L) domain :=
  fun _ hp => (smooth_at h hL hp).differentiableWithinAt

lemma real_diag (r : ℝ) : M b L (-(Real.exp r:ℂ),-(Real.exp r:ℂ)) = 1 := by
  rw [M,kernel_real,constant_diagonal h hL,normalization h hL,Complex.ofReal_one]

theorem unit {z : ℂ} (hz : z ≠ 0) : M b L (z,z) = 1 := by
  let f := fun w : ℂ => M b L (-Complex.exp w,-Complex.exp w)
  have hh : Differentiable ℂ f := by
    intro w
    exact (smooth_at h hL (p:=(-Complex.exp w,-Complex.exp w))
      ⟨neg_ne_zero.mpr (Complex.exp_ne_zero _),neg_ne_zero.mpr (Complex.exp_ne_zero _)⟩).comp
      w (show DifferentiableAt ℂ (fun u => (-Complex.exp u,-Complex.exp u)) w by fun_prop)
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have he : EqOn f (fun _ => 1) univ :=
    (hh.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
      (DifferentiableOn.analyticOnNhd (by fun_prop) isOpen_univ) isPreconnected_univ (mem_univ 0)
      (ht.frequently (.of_forall fun x => by
        simpa only [f,← Complex.ofReal_exp] using real_diag h hL x))
  have hy := he (mem_univ (Complex.log (-z)))
  simpa only [f,Complex.exp_log (neg_ne_zero.mpr hz),neg_neg] using hy

end Kpz.Profile.Schur.ComplexKernel
