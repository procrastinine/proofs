module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bounds for directional derivatives in a cell

At order k we allow a factor s to the power k in the derivative
bound. This keeps products of several rational factors at the same
scale. Only the derivatives up to order three are needed below.
-/

@[expose] public section
noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Kpz.Headline.Static.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x v : E} {s t A B : ℝ} {n : ℕ}

def directionD (v : E) (f : E → ℝ) : E → ℝ := fun x => fderiv ℝ f x v

def Jet : ℕ → ℝ → (E → ℝ) → E → ℝ → Prop
  | 0, _, f, x, A => |f x| ≤ A
  | n+1, s, f, x, A => |f x| ≤ A ∧ ContDiffAt ℝ ∞ f x ∧
      ∀ v : E, ‖v‖ ≤ 1 → Jet n s (directionD v f) x (A*s)

namespace Jet

lemma value (h : Jet n s f x A) : |f x| ≤ A := by
  cases n with
  | zero => exact h
  | succ => exact h.1

lemma nonneg (h : Jet n s f x A) : 0 ≤ A := (abs_nonneg _).trans h.value

lemma at_near (h : Jet (n+1) s f x A) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have hf : ContDiffAt ℝ 1 f x := h.2.1.of_le (by simp)
  exact (hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

lemma congr (h : Jet n s f x A) (he : g =ᶠ[𝓝 x] f) : Jet n s g x A := by
  induction n generalizing A f g with
  | zero => change |g x| ≤ A; rw [he.eq_of_nhds]; exact h.value
  | succ n ih =>
    refine ⟨by rw [he.eq_of_nhds]; exact h.value,h.2.1.congr_of_eventuallyEq he,fun v hv => ?_⟩
    exact ih (h.2.2 v hv) ((he.fderiv (𝕜 := ℝ)).mono fun _ hy => congrArg (fun L => L v) hy)

lemma lower (h : Jet (n+1) s f x A) : Jet n s f x A := by
  induction n generalizing A f with
  | zero => exact h.value
  | succ n ih => exact ⟨h.value,h.2.1,fun v hv => ih (h.2.2 v hv)⟩

lemma mono (h : Jet n s f x A) (hs : 0 ≤ s) (ht : s ≤ t) (hA : A ≤ B) :
    Jet n t f x B := by
  induction n generalizing A B f with
  | zero => exact h.value.trans hA
  | succ n ih =>
    exact ⟨h.value.trans hA,h.2.1,fun v hv => ih (h.2.2 v hv)
      (mul_le_mul hA ht hs (h.nonneg.trans hA))⟩

lemma bound (h : Jet n s f x A) (hs : 0 ≤ s) (hA : A ≤ B) : Jet n s f x B :=
  h.mono hs le_rfl hA

lemma const {c : ℝ} (n : ℕ) (x : E) (hs : 0 ≤ s) (hc : |c| ≤ A) :
    Jet n s (fun _ => c) x A := by
  induction n generalizing A c with
  | zero => exact hc
  | succ n ih =>
    refine ⟨hc,contDiffAt_const,fun v _ => ?_⟩
    have h' := (abs_nonneg c).trans hc
    have hz : directionD v (fun _ => c) = fun _ => 0 := by
      funext p
      simp [directionD]
    rw [hz]
    exact ih (by rw [abs_zero]; positivity)

lemma add (hf : Jet n s f x A) (hg : Jet n s g x B) :
    Jet n s (fun y => f y+g y) x (A+B) := by
  induction n generalizing A B f g with
  | zero => exact (abs_add_le _ _).trans (add_le_add hf.value hg.value)
  | succ n ih =>
    refine ⟨(abs_add_le _ _).trans (add_le_add hf.value hg.value),hf.2.1.add hg.2.1,
      fun v hv => ?_⟩
    rw [add_mul]
    refine (ih (hf.2.2 v hv) (hg.2.2 v hv)).congr ?_
    filter_upwards [hf.at_near,hg.at_near] with y hy hz
    simp [directionD,fderiv_fun_add hy hz]

lemma neg (hf : Jet n s f x A) : Jet n s (fun y => -f y) x A := by
  induction n generalizing A f with
  | zero => simpa only [Jet,abs_neg] using hf.value
  | succ n ih =>
    refine ⟨by rw [abs_neg]; exact hf.value,hf.2.1.neg,fun v hv => ?_⟩
    refine (ih (hf.2.2 v hv)).congr ?_
    filter_upwards [hf.at_near] with y hy
    simp [directionD,fderiv_fun_neg]

lemma sub (hf : Jet n s f x A) (hg : Jet n s g x B) :
    Jet n s (fun y => f y-g y) x (A+B) := hf.add hg.neg

lemma mul (hf : Jet n s f x A) (hg : Jet n s g x B) :
    Jet n s (fun y => f y*g y) x (2^n*A*B) := by
  have h : ∀ {f g : E → ℝ} {A B : ℝ}, |f x| ≤ A → |g x| ≤ B → |f x*g x| ≤ A*B := by
    intro f g A B h₁ h₂
    rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  induction n generalizing A B f g with
  | zero => simpa [Jet] using h hf.value hg.value
  | succ n ih =>
    have h' : A*B ≤ 2^(n+1)*A*B := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hf.nonneg hg.nonneg)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    refine ⟨(h hf.value hg.value).trans h',hf.2.1.mul hg.2.1,fun v hv => ?_⟩
    have h1 := ih hf.lower (hg.2.2 v hv)
    have h2 := ih hg.lower (hf.2.2 v hv)
    rw [show 2^(n+1)*A*B*s = 2^n*A*(B*s)+2^n*B*(A*s) by ring]
    refine (h1.add h2).congr ?_
    filter_upwards [hf.at_near,hg.at_near] with y hy hz
    simp [directionD,fderiv_fun_mul hy hz]

lemma scale (hf : Jet n s f x A) (c : ℝ) :
    Jet n s (fun y => c*f y) x (|c| * A) := by
  induction n generalizing A f with
  | zero => exact (abs_mul c _).trans_le (mul_le_mul_of_nonneg_left hf.value (abs_nonneg _))
  | succ n ih =>
    refine ⟨(abs_mul c _).trans_le (mul_le_mul_of_nonneg_left hf.value (abs_nonneg _)),
      contDiffAt_const.mul hf.2.1,fun v hv => ?_⟩
    rw [mul_assoc]
    refine (ih (hf.2.2 v hv)).congr ?_
    filter_upwards [hf.at_near] with y hy
    simp [directionD,fderiv_const_mul hy c]

lemma square (hf : Jet n s f x A) :
    Jet n s (fun y => f y ^ 2) x (2^n*A*A) := by simp_rw [sq]; exact hf.mul hf

private lemma d_inv (hf : Jet (n+1) s f x A) (hx : f x ≠ 0) (v : E) :
    directionD v (fun y => (f y)⁻¹) =ᶠ[𝓝 x]
      fun y => -((f y)⁻¹*(f y)⁻¹*directionD v f y) := by
  filter_upwards [hf.at_near,hf.2.1.continuousAt.eventually_ne hx] with y hy hz
  unfold directionD
  have he := ((hasDerivAt_inv hz).comp_hasFDerivAt y hy.hasFDerivAt).fderiv
  change fderiv ℝ (Inv.inv ∘ f) y v = _
  rw [he,smul_apply,smul_eq_mul]
  simp only [sq, mul_inv]
  ring

def reciprocal : ℕ → ℝ
  | 0 => 256
  | n+1 => 256 + 2^n*(2^n*reciprocal n*reciprocal n)*10^6

lemma inv (hf : Jet n 1 f x A) (hL : 1/256 ≤ f x)
    (hs : 1 ≤ s) (hA : A ≤ 10^6*s) :
    Jet n s (fun y => (f y)⁻¹) x (reciprocal n) := by
  have hp : 0 < f x := by linarith
  have h₀ : |(f x)⁻¹| ≤ 256 := by
    rw [abs_of_pos (by positivity),inv_le_comm₀ hp (by norm_num),←one_div]
    exact hL
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have h := ih hf.lower
    have hn := h.nonneg
    refine ⟨h₀.trans (le_add_of_nonneg_right (by positivity : 0 ≤
      2^n*(2^n*reciprocal n*reciprocal n)*10^6)),hf.2.1.inv hp.ne',fun v hv => ?_⟩
    have hv' := (hf.2.2 v hv).mono zero_le_one hs ((mul_one A).le.trans hA)
    refine (((h.mul h).mul hv').neg.bound (zero_le_one.trans hs) ?_).congr (d_inv hf hp.ne' v)
    rw [reciprocal,add_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact le_of_eq (by ring)

lemma reciprocal_three : reciprocal 3 ≤ 10^68 := by norm_num [reciprocal]

lemma gradient (hf : Jet (n+1) s f x A) (hs : 0 ≤ s) :
    ‖fderiv ℝ f x‖ ≤ A*s := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hf.nonneg hs) fun v hv => ?_
  rw [Real.norm_eq_abs]
  exact (hf.2.2 v hv.le).value

lemma linear (L : E →L[ℝ] ℝ) (n : ℕ) (hL : ∀ y, ‖L y‖ ≤ ‖y‖)
    (hx : |L x| ≤ A) (hA : 1 ≤ A) : Jet n 1 L x A := by
  cases n with
  | zero => exact hx
  | succ n =>
    refine ⟨hx,L.contDiff.contDiffAt,fun v hv => ?_⟩
    have he : directionD v L = fun _ => L v := by
      funext y
      rw [directionD,L.fderiv]
    rw [he,mul_one]
    exact const _ _ zero_le_one (by rw [←Real.norm_eq_abs]; exact (hL _).trans (hv.trans hA))

lemma affine (L : E →L[ℝ] ℝ) (b : ℝ) (hL : ∀ y, ‖L y‖ ≤ ‖y‖)
    {g : ℝ → ℝ} (h : Jet n s g (L x+b) A) :
    Jet n s (fun y => g (L y+b)) x A := by
  induction n generalizing g A with
  | zero => exact h.value
  | succ n ih =>
    have hu : ContDiff ℝ ∞ (fun y => L y+b) := L.contDiff.add contDiff_const
    refine ⟨h.value,h.2.1.comp x hu.contDiffAt,fun v hv => ?_⟩
    refine (ih (h.2.2 (L v) ((hL _).trans hv))).congr ?_
    have h₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (L y+b) :=
      hu.continuous.continuousAt.eventually h.at_near
    filter_upwards [h₁] with y hy
    change (fderiv ℝ (g ∘ (fun z => L z+b)) y) v = fderiv ℝ g (L y+b) (L v)
    have hw : HasFDerivAt (fun z => L z+b) L y := L.hasFDerivAt.add_const b
    rw [fderiv_comp y hy hw.differentiableAt,hw.fderiv]
    rfl

lemma project (L : E →L[ℝ] ℝ) (hL : ∀ y, ‖L y‖ ≤ ‖y‖)
    {g : ℝ → ℝ} (h : Jet n s g (L x) A) :
    Jet n s (fun y => g (L y)) x A := by
  simpa only [add_zero] using affine L 0 hL (x := x) (g := g) (n := n) (s := s) (A := A)
    (by simpa only [add_zero])

end Jet
end Kpz.Headline.Static.Comparison
