module

public import Kpz.Profile.WavePhaseResidues
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Complex.Basic

/-!
# Differentiation at coincident row parameters

Factoring out the displacement in both residues leaves an expression
continuous at every pair of nonorthogonal limiting lines. Consequently
a varying projection need only converge. The two complex coefficients
give commutator insertions after conjugation.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

def point (w h : ℂ) (t : ℝ) := w + (t:ℂ)*h

@[simp] lemma point_zero (w h : ℂ) : point w h 0 = w := by simp [point]

variable {w h v c : ℂ}

lemma mass_ne (hw : w ≠ conj w) (hc : c ≠ 0) : mass w w c ≠ 0 := by
  have hh : height w ≠ 0 := sub_ne_zero.mpr hw
  simpa [mass] using mul_ne_zero (mul_ne_zero hh hh) hc

section Algebra
variable {F : Type*} [Ring F] [Algebra ℂ F]

def oblique (c : ℂ) (E Q : F) := c⁻¹ • (E*Q)

def generator (w h v : ℂ) (R S : F) :=
  -(h/(v-w)) • R - (conj h/(v-conj w)) • S

def variation (w h v : ℂ) (t : ℝ) (c : ℂ) (E Q : F) :=
  let z := point w h t
  let m := mass w z c
  (v-w)⁻¹ • (((height w*h*conj (z-w))/m) • Q + ((height w*height z*h)/m) • (E*Q)) +
  (v-conj z)⁻¹ • (((-height z*(z-w)*conj h)/m) • E -
    ((height w*height z*conj h)/m) • (Q*E))

theorem increment {E Q : F} (t : ℝ) (he : E*E=E) (het : E*Q*E = c • E)
    (hm : mass w (point w h t) c ≠ 0) (hv : v ≠ w) (hv' : v ≠ conj (point w h t)) :
    conjugator w (point w h t) c v E Q - 1 = (t:ℂ) • variation w h v t c E Q := by
  rw [residues he het hm hv hv']
  simp only [variation,residueA,residueC,point,add_sub_cancel_left,map_mul,
    Complex.conj_ofReal,div_eq_mul_inv]
  module

theorem variation_zero (hw : w ≠ conj w) (hc : c ≠ 0) (h v : ℂ) (P Q : F) :
    variation w h v 0 c P Q = generator w h v (oblique c P Q) (-oblique c Q P) := by
  have hh : height w ≠ 0 := sub_ne_zero.mpr hw
  have he : ∀ u : ℂ, height w*height w*u/mass w w c = -(u/c) := by
    intro u
    simp only [mass,sub_self,zero_mul,zero_sub]
    field_simp
  simp only [variation,point_zero,sub_self,map_zero,mul_zero,zero_mul,zero_smul,
    he,generator,oblique,div_eq_mul_inv]
  module

theorem star_oblique [StarRing F] [StarModule ℂ F] (hc : conj c = c)
    {P Q : F} (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q) :
    star (oblique c P Q) = oblique c Q P := by
  rw [oblique,oblique,star_smul,star_mul,star_inv₀,hp.star_eq,hq.star_eq,Complex.star_def,hc]

end Algebra

section Limits
variable {F α : Type*} [NormedRing F] [NormedAlgebra ℂ F]
  {l : Filter α} {t : α → ℝ} {E : α → F} {m : α → ℂ} {P Q : F}

lemma point_tendsto (w h : ℂ) (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun a => point w h (t a)) l (𝓝 w) := by
  have hp : ContinuousAt (point w h) 0 := by unfold point; fun_prop
  simpa only [point_zero,Function.comp_def] using hp.tendsto.comp ht

lemma mass_tendsto (w h : ℂ) (ht : Tendsto t l (𝓝 0)) (hm : Tendsto m l (𝓝 c)) :
    Tendsto (fun a => mass w (point w h (t a)) (m a)) l (𝓝 (mass w w c)) := by
  have hp : ContinuousAt (fun p : ℂ × ℂ => mass w p.1 p.2) (w,c) := by
    unfold mass height
    fun_prop
  exact hp.tendsto.comp ((point_tendsto w h ht).prodMk_nhds hm)

lemma variation_limit (ht : Tendsto t l (𝓝 0)) (hm : Tendsto m l (𝓝 c))
    (he : Tendsto E l (𝓝 P)) (hw : w ≠ conj w) (hc : c ≠ 0) (hv : v ≠ conj w)
    (h : ℂ) (Q : F) :
    Tendsto (fun a => variation w h v (t a) (m a) (E a) Q) l
      (𝓝 (generator w h v (oblique c P Q) (-oblique c Q P))) := by
  have h₁ := point_tendsto w h ht
  have h₂ := mass_tendsto w h ht hm
  have h₃ := mass_ne hw hc
  have h₄ := sub_ne_zero.mpr hv
  have h₅ := Complex.continuous_conj.continuousAt.tendsto.comp h₁
  have h₆ := (h₁.sub h₅)
  have h₇ := Complex.continuous_conj.continuousAt.tendsto.comp (h₁.sub_const w)
  have ht' : Tendsto (fun a => height (point w h (t a))) l (𝓝 (height w)) := h₆
  rw [← variation_zero hw hc h v P Q]
  simp only [variation,point_zero]
  exact (((((h₇.const_mul (height w*h)).div h₂ h₃).smul tendsto_const_nhds).add
    ((((ht'.const_mul (height w)).mul_const h).div h₂ h₃).smul (he.mul_const Q))).const_smul
    (v-w)⁻¹).add
    (((tendsto_const_nhds.sub h₅).inv₀ h₄).smul
      (((((ht'.neg.mul (h₁.sub_const w)).mul_const (conj h)).div h₂ h₃).smul he).sub
        ((((ht'.const_mul (height w)).mul_const (conj h)).div h₂ h₃).smul (he.const_mul Q))))

theorem conjugator_limit (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ a in l, t a ≠ 0)
    (hm : Tendsto m l (𝓝 c)) (he : Tendsto E l (𝓝 P))
    (he' : ∀ᶠ a in l, E a * E a = E a ∧ E a * Q * E a = m a • E a)
    (hw : w ≠ conj w) (hc : c ≠ 0) (hv : v ≠ w) (hv' : v ≠ conj w) (h : ℂ) :
    Tendsto (fun a => (t a : ℂ)⁻¹ • (conjugator w (point w h (t a)) (m a) v (E a) Q - 1))
      l (𝓝 (generator w h v (oblique c P Q) (-oblique c Q P))) := by
  refine (variation_limit ht hm he hw hc hv' h Q).congr' ?_
  have h₁ := Complex.continuous_conj.continuousAt.tendsto.comp (point_tendsto w h ht)
  filter_upwards [ht',he',(mass_tendsto w h ht hm).eventually_ne (mass_ne hw hc),
    h₁.eventually_ne hv'.symm] with a ha he₁ hm₁ hv₁
  rw [increment _ he₁.1 he₁.2 hm₁ hv (Ne.symm hv₁),smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha),one_smul]

def conjugate (D R : F) := D * R * Ring.inverse D

def quotient (t : ℝ) (D R : F) := (Complex.I*(t:ℂ))⁻¹ • (conjugate D R - R)

lemma quotient_eq {D : F} (hu : IsUnit D) (R : F) (t : ℝ) :
    quotient t D R =
      -Complex.I • (((t:ℂ)⁻¹ • (D-1) * R - R * ((t:ℂ)⁻¹ • (D-1))) * Ring.inverse D) := by
  have he : conjugate D R - R = ((D-1)*R - R*(D-1))*Ring.inverse D := by
    rw [sub_mul D 1 R,mul_sub,one_mul,mul_one,sub_sub_sub_cancel_right,sub_mul,
      mul_assoc R D,Ring.mul_inverse_cancel D hu,mul_one]
    rfl
  rw [quotient,he,smul_mul_assoc (t:ℂ)⁻¹,mul_smul_comm (t:ℂ)⁻¹,← smul_sub,
    smul_mul_assoc,smul_smul,mul_inv,Complex.inv_I]

lemma unit_limit {D : α → F} {G : F} (ht : Tendsto t l (𝓝 0))
    (ht' : ∀ᶠ a in l, t a ≠ 0) (hd : Tendsto (fun a => (t a : ℂ)⁻¹ • (D a - 1)) l (𝓝 G)) :
    Tendsto D l (𝓝 1) := by
  have hi := ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).smul hd).add_const 1
  rw [Complex.ofReal_zero,zero_smul,zero_add] at hi
  refine hi.congr' ?_
  filter_upwards [ht'] with a ha
  rw [Function.comp_apply,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha),one_smul,
    sub_add_cancel]

theorem quotient_limit [CompleteSpace F] {D : α → F} {G : F} (ht : Tendsto t l (𝓝 0))
    (ht' : ∀ᶠ a in l, t a ≠ 0) (hd : Tendsto (fun a => (t a : ℂ)⁻¹ • (D a - 1)) l (𝓝 G))
    (R : F) : Tendsto (fun a => quotient (t a) (D a) R) l (𝓝 (-Complex.I • (G*R-R*G))) := by
  have hu := unit_limit ht ht' hd
  have h₀ : ContinuousAt Ring.inverse (1:F) := NormedRing.inverse_continuousAt (1 : Fˣ)
  have h₁ := h₀.tendsto.comp hu
  rw [Ring.inverse_one] at h₁
  have hh := (((hd.mul_const R).sub (hd.const_mul R)).mul h₁).const_smul (-Complex.I)
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [hu.eventually (Units.isOpen.eventually_mem
    (show (1:F) ∈ {x | IsUnit x} from isUnit_one))] with a ha
  exact (quotient_eq ha R (t a)).symm

def insertion (w v : ℂ) (X R : F) :=
  Complex.I • ((v-w)⁻¹ • (X*R-R*X))

lemma split_insertion (w h v : ℂ) (X Y R : F) :
    -Complex.I • (generator w h v X Y * R - R * generator w h v X Y) =
      h • insertion w v X R + conj h • insertion (conj w) v Y R := by
  simp only [insertion,generator,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,div_eq_mul_inv]
  module

theorem insertion_limit [CompleteSpace F] (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ a in l, t a ≠ 0)
    (hm : Tendsto m l (𝓝 c)) (he : Tendsto E l (𝓝 P))
    (he' : ∀ᶠ a in l, E a * E a = E a ∧ E a * Q * E a = m a • E a)
    (hw : w ≠ conj w) (hc : c ≠ 0) (hv : v ≠ w) (hv' : v ≠ conj w) (h : ℂ) (R : F) :
    Tendsto (fun a => quotient (t a) (conjugator w (point w h (t a)) (m a) v (E a) Q) R)
      l (𝓝 (h • insertion w v (oblique c P Q) R +
        conj h • insertion (conj w) v (-oblique c Q P) R)) := by
  rw [← split_insertion]
  exact quotient_limit ht ht' (conjugator_limit ht ht' hm he he' hw hc hv hv' h) R

end Limits

end Kpz.Profile.PhaseWord
