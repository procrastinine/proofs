module

public import Kpz.Profile.WaveSquareRiemann
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The second derivative of an analytic one-site mean

If the first derivative vanishes for every direction, the single-site
mean is tangent to an exponential in the squared width. The error per
unit time tends to zero even if the direction varies with the width.
-/

@[expose] public section

noncomputable section

open Filter NormedSpace Set Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Increments

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] {f : X → ℂ → E}

theorem parameter_derivative (hc : Continuous (Function.uncurry f))
    (hd : ∀ a, Differentiable ℂ (f a)) :
    Continuous (Function.uncurry (deriv ∘ f)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a,z⟩
  have ht : TendstoLocallyUniformlyOn (fun p : X × ℂ => f p.1) (f a) (𝓝 (a,z)) univ := by
    rw [isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro w _
    rw [← nhds_prod_eq]
    refine Tendsto.mono_right ?_ (nhds_le_uniformity (f a w))
    exact ((hd a).continuous.comp continuous_snd |>.prodMk
      (hc.comp (continuous_fst.fst.prodMk continuous_snd))).tendsto _
  have h := ht.deriv (.of_forall fun _ => (hd _).differentiableOn) isOpen_univ
  rw [tendstoLocallyUniformlyOn_univ] at h
  exact h.tendsto_comp (hd a |>.analyticAt z |>.deriv |>.continuousAt)
    (continuous_snd.tendsto (a,z))

theorem second_bound {g : ℂ → E} {ε : ℝ} {z : ℂ}
    (hd : Differentiable ℂ g) (h₁ : deriv g 0 = 0) (he : 0 ≤ ε)
    (hd₂ : ∀ x ∈ closedBall (0:ℂ) ‖z‖, ‖deriv (deriv g) x‖ ≤ ε) :
    ‖g z - g 0‖ ≤ ε * ‖z‖^2 := by
  let B := closedBall (0:ℂ) ‖z‖
  have hz : 0 ∈ B := mem_closedBall_self (norm_nonneg _)
  have hw : z ∈ B := mem_closedBall.mpr (by simp)
  have hv : Convex ℝ B := convex_closedBall _ _
  have hd₁ (x : ℂ) (hx : x ∈ B) : ‖deriv g x‖ ≤ ε * ‖z‖ := by
    have h₃ := hv.norm_image_sub_le_of_norm_deriv_le (f := deriv g)
      (fun y _ => (hd.analyticAt y).deriv.differentiableAt) hd₂ hz hx
    rw [h₁,sub_zero,sub_zero] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_left
      (by simpa using mem_closedBall.mp hx) he)
  have h₃ := hv.norm_image_sub_le_of_norm_deriv_le (f := g) (fun y _ => hd y) hd₁ hz hw
  rwa [sub_zero,mul_assoc,← sq] at h₃

theorem second_small (hc : Continuous (Function.uncurry f)) (hd : ∀ a, Differentiable ℂ (f a))
    (h₀ : ∀ a, f a 0 = 0) (h₁ : ∀ a, deriv (f a) 0 = 0) {a : X}
    (h₂ : deriv (deriv (f a)) 0 = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : X × ℂ in 𝓝 (a,0), ‖f p.1 p.2‖ ≤ ε * ‖p.2‖^2 := by
  have h' : ∀ b, Differentiable ℂ ((deriv ∘ f) b) :=
    fun b z => ((hd b).analyticAt z).deriv.differentiableAt
  have hh := parameter_derivative (parameter_derivative hc hd) h'
  have hs : ∀ᶠ p : X × ℂ in 𝓝 (a,0), ‖deriv (deriv (f p.1)) p.2‖ < ε :=
    (hh.norm.continuousAt (x := (a,0))).eventually (gt_mem_nhds (by
      change ‖deriv (deriv (f a)) 0‖ < ε
      rwa [h₂,norm_zero]))
  rw [Filter.Eventually,nhds_prod_eq] at hs
  obtain ⟨U,hU,V,hV,hb⟩ := mem_prod_iff.mp hs
  obtain ⟨r,hr,hV'⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [show U ×ˢ ball (0:ℂ) r ∈ 𝓝 (a,0) by
    rw [nhds_prod_eq]; exact prod_mem_prod hU (ball_mem_nhds _ hr)] with p hp
  let B := closedBall (0:ℂ) ‖p.2‖
  have hd₂ (x : ℂ) (hx : x ∈ B) : ‖deriv (deriv (f p.1)) x‖ ≤ ε := by
    have hy : x ∈ V := hV' (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt
      (by simpa using mem_ball.mp hp.2)))
    exact le_of_lt (hb (show (p.1,x) ∈ U ×ˢ V from ⟨hp.1,hy⟩))
  have h₃ := second_bound (hd p.1) (h₁ p.1) he.le hd₂
  rwa [h₀,sub_zero] at h₃

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def generator (g : ℂ → A) : A := (2:ℂ)⁻¹ • deriv (deriv g) 0

def quadratic (D : A) (z : ℂ) := exp (z^2 • D)

lemma quadratic_first (D : A) (z : ℂ) :
    HasDerivAt (quadratic D) ((2*z) • (quadratic D z * D)) z := by
  have h := (hasDerivAt_exp_smul_const D (z^2)).scomp z ((hasDerivAt_id' z).pow 2)
  simpa only [Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one] using! h

lemma quadratic_second (D : A) : deriv (deriv (quadratic D)) 0 = (2:ℂ) • D := by
  have hm : deriv (quadratic D) = fun z => (2*z) • (quadratic D z * D) :=
    funext fun z => (quadratic_first D z).deriv
  rw [hm]
  have hs := ((hasDerivAt_id' (0:ℂ)).const_mul 2).smul
    ((quadratic_first D 0).mul_const D)
  simpa [quadratic] using! hs.deriv

structure Response (f : X → ℂ → A) : Prop where
  continuous : Continuous (Function.uncurry f)
  regular : ∀ a, Differentiable ℂ (f a)
  zero : ∀ a, f a 0 = 1
  centered : ∀ a, deriv (f a) 0 = 0

theorem Response.small {g : X → ℂ → A} (hg : Response g) (a : X) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ p : X × ℂ in 𝓝 (a,0),
      ‖g p.1 p.2 - quadratic (generator (g a)) p.2‖ ≤ ε * ‖p.2‖^2 := by
  let D := generator (g a)
  let q := quadratic D
  have hq : Differentiable ℂ q := fun z => (quadratic_first D z).differentiableAt
  have hc : Continuous (Function.uncurry (fun b z => g b z - q z)) :=
    hg.continuous.sub (hq.continuous.comp continuous_snd)
  have hd (b : X) : deriv (fun z => g b z - q z) = deriv (g b) - deriv q :=
    funext fun z => ((hg.regular b z).hasDerivAt.sub (hq z).hasDerivAt).deriv
  refine second_small hc (fun b => (hg.regular b).sub hq) ?_ ?_ ?_ he
  · intro b
    simp [q,quadratic,hg.zero]
  · intro b
    rw [hd,Pi.sub_apply,hg.centered,(quadratic_first D 0).deriv]
    simp
  rw [hd,deriv_sub ((hg.regular a).analyticAt 0).deriv.differentiableAt
    (hq.analyticAt 0).deriv.differentiableAt,quadratic_second]
  simp [D,generator]

namespace Response

variable [NormOneClass A] {g : X → ℂ → A}

theorem bounded (hg : Response g) {K : Set X} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖g a z‖ ≤ Real.exp (C*‖z‖^2) := by
  have hd : ∀ a, Differentiable ℂ ((deriv ∘ g) a) :=
    fun a z => ((hg.regular a).analyticAt z).deriv.differentiableAt
  have hc := parameter_derivative (parameter_derivative hg.continuous hg.regular) hd
  obtain ⟨M,hM⟩ := (hk.prod (isCompact_closedBall (0:ℂ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro a ha z hz
  have hu := second_bound (z := z) (hg.regular a) (hg.centered a)
    (le_max_right M 0) (fun w hw =>
      (hM (a,w) ⟨ha,closedBall_subset_closedBall hz hw⟩).trans (le_max_left _ _))
  rw [hg.zero] at hu
  have hu' := norm_add_le (g a z - 1) (1:A)
  rw [sub_add_cancel,norm_one] at hu'
  exact hu'.trans ((add_le_add_left hu 1).trans (Real.add_one_le_exp _))

theorem limit (hg : Response g) {σ : ℕ → Type*} {L : ∀ j, List (σ j)}
    {a : X} {v : ∀ j, σ j → X} {r : ∀ j, σ j → ℝ} {T : ℝ}
    (ht : ∀ j, elapsed (L j) (fun i => (r j i)^2) = T)
    (hc : ∀ U ∈ 𝓝 (a,(0:ℂ)), ∀ᶠ j in atTop, ∀ i ∈ L j, (v j i,(r j i:ℂ)) ∈ U) :
    Tendsto (fun j => ((L j).map (fun i => g (v j i) (r j i))).prod) atTop
      (𝓝 (exp (T • generator (g a)))) := by
  refine converges (τ := fun j i => (r j i)^2) (L := L)
    (V := fun j i => g (v j i) (r j i)) (fun _ _ _ => sq_nonneg _) ht ?_
  intro ε he
  filter_upwards [hc _ (hg.small a he)] with j hj
  intro i hi
  simpa only [quadratic,← Complex.ofReal_pow,Complex.coe_smul,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] using hj i hi

end Response

end Kpz.Profile.UniformColour.Certificate.Square.Increments
