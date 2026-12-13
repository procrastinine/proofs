module

public import Squeezing.WardKernel

@[expose] public section

/-!
# An exact source bound across a single reflection plane

On two reflected halves let the interaction be a negative sum of
paired channels. If the charge is a difference of matching one-sided
channels, its source can be absorbed by a scalar quadratic cost in the
energy. No spectral gap or time approximation is required.
-/

noncomputable section
namespace Squeezing.Ward.Halves
open GuardHilbert
open scoped InnerProductSpace

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ι : Type*} [Fintype ι]

def elementRe (p : Halves V F) (H : V →L[ℂ] V) (x y u v : F) :=
  (inner ℂ (p.pair x y) (H (p.pair u v))).re

/-- J gives the nonnegative crossing weights. The coefficient of the
charge source in channel i is J i times t i. -/
structure Interface (p : Halves V F) (H Q : V →L[ℂ] V) (J t : ι → ℝ) where
  core : F → F → ℂ
  channel : ι → F → F → ℂ
  weights : ∀ i, 0 ≤ J i
  energy : ∀ x y u v, p.elementRe H x y u v =
    (core x u * inner ℂ v y + inner ℂ x u * star (core y v)).re -
    ∑ i, J i * (channel i x u * star (channel i y v)).re
  charge : ∀ x y u v, p.elementRe Q x y u v =
    ∑ i, J i * t i *
      (channel i x u * inner ℂ v y - inner ℂ x u * star (channel i y v)).re

def weight (J t : ι → ℝ) := ∑ i, J i * (t i)^2

variable {p : Halves V F} {H Q : V →L[ℂ] V} {J t : ι → ℝ}

/-- Complete one square for each channel, including channels of weight
zero. -/
theorem channel_square (x y : ℂ) (u d t : ℝ) (hd : d^2 = d) :
    2*((x*star y).re + u*t*(x*(d:ℂ)-(d:ℂ)*star y).re) ≤
      (x*star x).re + (y*star y).re + u^2*t^2*d := by
  simp only [Complex.star_def,Complex.sub_re,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  linarith only [sq_nonneg (x.re-y.re-u*t*d),sq_nonneg (x.im-y.im),
    congrArg (fun z : ℝ => u^2*t^2*z) hd]

theorem Interface.element (b : Interface p H Q J t)
    (x y u v : F) (r d : ℝ) (hd : d^2=d)
    (hx : inner ℂ x u = (d:ℂ)) (hy : inner ℂ y v = (d:ℂ)) :
    p.elementRe H x x u u + p.elementRe H y y v v ≤
      2*p.elementRe (field H Q r) x y u v + weight J t*r^2*d := by
  have hf : p.elementRe (field H Q r) x y u v =
      p.elementRe H x y u v-r*p.elementRe Q x y u v := by
    unfold elementRe field
    rw [sub_apply,smul_apply,inner_sub_right,inner_smul_right,Complex.sub_re,
      Complex.re_ofReal_mul]
  have hx' : inner ℂ u x = (d:ℂ) := by rw [←inner_conj_symm,hx,Complex.conj_ofReal]
  have hy' : inner ℂ v y = (d:ℂ) := by rw [←inner_conj_symm,hy,Complex.conj_ofReal]
  rw [hf,b.energy,b.energy,b.energy,b.charge,hx,hy,hx',hy',weight]
  have hs : ∑ i, (2 * (J i*(b.channel i x u * star (b.channel i y v)).re +
      r*(J i*t i*(b.channel i x u*(d:ℂ)-(d:ℂ)*star (b.channel i y v)).re))) ≤
      ∑ i, (J i*(b.channel i x u*star (b.channel i x u)).re +
        J i*(b.channel i y v*star (b.channel i y v)).re + J i*(t i)^2*r^2*d) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left
      (channel_square (b.channel i x u) (b.channel i y v) r d (t i) hd) (b.weights i)]
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul] at hs
  simp only [Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,Complex.conj_re] at hs ⊢
  linarith only [hs]

theorem Interface.packet_bound {α : Type*} [Fintype α] (b : Interface p H Q J t)
    {s : α → ℝ} {x y : α → F} (hs : ∀ i, 0 ≤ s i) (hx : Frame s x) (hy : Frame s y) (r : ℝ) :
    expval H (p.packet s x x) + expval H (p.packet s y y) ≤
      2*expval (field H Q r) (p.packet s x y) + weight J t*r^2*‖p.packet s x y‖^2 := by
  classical
  let d (i j : α) : ℝ := if i=j then 1 else 0
  have hd : ∑ i, ∑ j, s i*s j*d i j = ∑ i, (s i)^2 := by
    simp [d,sq]
  have hframe {z : α → F} (hz : Frame s z) {i : α} (hi : s i ≠ 0) (j : α) :
      inner ℂ (z i) (z j) = (d i j:ℂ) := by
    by_cases he : i=j
    · subst j
      simp [d,inner_self_eq_norm_sq_to_K,hz.2 i hi]
    simp [d,he,hz.1 i j he]
  rw [p.packet_norm hx hy,←hd,expval,expval,expval,
    p.packet_element,p.packet_element,p.packet_element]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hi : s i = 0
  · simp [hi]
  have hd' : (d i j)^2 = d i j := by unfold d; split <;> simp
  have h := b.element (x i) (y i) (x j) (y j) r _ hd' (hframe hx hi j) (hframe hy hi j)
  unfold elementRe at h
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (hs i) (hs j))]

variable [FiniteDimensional ℂ F] [Nontrivial F]

/-- Global supporting parabola, with the sum of squared source
coefficients divided by the channel weights as its curvature. -/
theorem Interface.parabola (b : Interface p H Q J t)
    {E : ℝ} (hl : ∀ v, E*‖v‖^2 ≤ expval H v) (r : ℝ) (v : V) :
    (E-weight J t/2*r^2)*‖v‖^2 ≤ expval (field H Q r) v := by
  obtain ⟨s,x,y,hs,hx,hy,hv⟩ := p.schmidt v
  have he := b.packet_bound hs hx hy r
  have hL := hl (p.packet s x x)
  have hR := hl (p.packet s y y)
  rw [p.packet_norm hx hx] at hL
  rw [p.packet_norm hy hy] at hR
  rw [←hv] at he
  have hn : ‖v‖^2 = ∑ i, (s i)^2 := by rw [hv,p.packet_norm hx hy]
  rw [←hn] at hL hR
  linarith only [he,hL,hR]

theorem Interface.susceptibility (b : Interface p H Q J t)
    {E C : ℝ} (hl : ∀ v, E*‖v‖^2 ≤ expval H v) (hc : weight J t ≤ C) :
    SusceptibilityBound H Q E C := by
  intro u hu
  refine Filter.Eventually.of_forall fun r v => ?_
  linarith only [b.parabola hl r v,mul_le_mul_of_nonneg_right (hc.trans hu.le)
    (show 0 ≤ r^2*‖v‖^2 by positivity)]

end Squeezing.Ward.Halves
