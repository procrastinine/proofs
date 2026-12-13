module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Rotations mixing two coordinates of a complex unit vector

The infinitesimal rotation transfers squared length across a coordinate
cut. Its two real components will give the recursion for the moments of
the total squared length on the selected side.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real
open scoped ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {D : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The direction is uniform in complex dimension D. This formulation
also applies to conditional probability spaces. -/
structure UnitaryLaw (μ : Measure Ω) (X : Ω → Fin D → ℂ) : Prop where
  measurable : Measurable X
  unit : ∀ᵐ ω ∂μ, ∑ i, ‖X ω i‖^2 = 1
  rotate : ∀ U : Matrix (Fin D) (Fin D) ℂ, Uᴴ * U = 1 →
    μ.map (fun ω => U *ᵥ X ω) = μ.map X

namespace Rotation

variable {i j : Fin D} {z : ℂ} {t : ℝ} {x : Fin D → ℂ}

def turn (i j : Fin D) (z : ℂ) (t : ℝ) :=
  (1 : Matrix (Fin D) (Fin D) ℂ) + single i i ((cos t:ℂ)-1) +
    single j j ((cos t:ℂ)-1) + single i j (sin t*z) + single j i (-(sin t:ℂ)*conj z)

private lemma adjoint : (turn i j z t)ᴴ = turn i j z (-t) := by
  simp [turn,-Complex.ofReal_cos,-Complex.ofReal_sin]
  abel

lemma first (h : i ≠ j) :
    (turn i j z t *ᵥ x) i = cos t * x i + sin t * (z*x j) := by
  simp [turn,add_mulVec,single_mulVec,h]
  ring

private lemma second (h : i ≠ j) :
    (turn i j z t *ᵥ x) j = cos t * x j - sin t * (conj z*x i) := by
  simp [turn,add_mulVec,single_mulVec,h.symm]
  ring

private lemma fixed {k : Fin D} (hi : k ≠ i) (hj : k ≠ j) :
    (turn i j z t *ᵥ x) k = x k := by
  simp [turn,add_mulVec,single_mulVec,hi,hj]

lemma unitary (h : i ≠ j) (hz : ‖z‖ = 1) :
    (turn i j z t)ᴴ * turn i j z t = 1 := by
  have hs : (sin t:ℂ)^2 + (cos t:ℂ)^2 = 1 := by exact_mod_cast sin_sq_add_cos_sq t
  have he : z * conj z = 1 := by rw [Complex.mul_conj',hz]; norm_num
  rw [adjoint]
  apply Matrix.mulVec_injective
  funext v k
  rw [← mulVec_mulVec,one_mulVec]
  by_cases hi : k = i
  · subst k
    rw [first h,first h,second h,cos_neg,sin_neg,Complex.ofReal_neg]
    linear_combination (v i) * hs + ((sin t:ℂ)^2 * v i) * he
  by_cases hj : k = j
  · subst k
    rw [second h,first h,second h,cos_neg,sin_neg,Complex.ofReal_neg]
    linear_combination (v j) * hs + ((sin t:ℂ)^2 * v j) * he
  rw [fixed hi hj,fixed hi hj]

def mass (s : Finset (Fin D)) (x : Fin D → ℂ) := ∑ k ∈ s, ‖x k‖^2

def mixed (i j : Fin D) (z : ℂ) (x : Fin D → ℂ) := (conj (x i) * (z*x j)).re

def change (i j : Fin D) (x : Fin D → ℂ) := ‖x j‖^2 - ‖x i‖^2

private lemma rotated_mass (u v : ℂ) (t : ℝ) :
    ‖(cos t:ℂ)*u + (sin t:ℂ)*v‖^2 =
      ‖u‖^2 + 2*cos t*sin t*(conj u*v).re + sin t^2*(‖v‖^2-‖u‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  linear_combination (u.re^2+u.im^2) * (sin_sq_add_cos_sq t)

lemma mass_eq {s : Finset (Fin D)} (hi : i ∈ s) (hj : j ∉ s) (hz : ‖z‖ = 1) :
    mass s (turn i j z t *ᵥ x) =
      mass s x + 2*cos t*sin t*mixed i j z x + sin t^2 * change i j x := by
  have h : i ≠ j := fun he => hj (he ▸ hi)
  unfold mass
  rw [← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase _ (fun k => ‖x k‖^2) hi]
  have he : (∑ k ∈ s.erase i, ‖(turn i j z t *ᵥ x) k‖^2) =
      ∑ k ∈ s.erase i, ‖x k‖^2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hki,hks⟩ := Finset.mem_erase.mp hk
    rw [fixed hki (show k ≠ j from fun he => hj (he ▸ hks))]
  rw [he,first h,rotated_mass,norm_mul,hz,one_mul]
  unfold change mixed
  ring

lemma mixed_eq (h : i ≠ j) (hz : ‖z‖ = 1) :
    mixed i j z (turn i j z t *ᵥ x) =
      (cos t^2-sin t^2)*mixed i j z x + cos t*sin t*change i j x := by
  have he : z * conj z = 1 := by rw [Complex.mul_conj',hz]; norm_num
  have hv : z * (turn i j z t *ᵥ x) j = cos t * (z*x j) - sin t*x i := by
    rw [second h]
    linear_combination -((sin t:ℂ)*x i) * he
  unfold mixed change
  rw [hv,first h,show ‖x j‖ = ‖z*x j‖ by rw [norm_mul,hz,one_mul]]
  generalize z*x j = v
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

lemma components (i j : Fin D) (x : Fin D → ℂ) :
    mixed i j 1 x ^ 2 + mixed i j Complex.I x ^ 2 = ‖x i‖^2 * ‖x j‖^2 := by
  simp only [mixed,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  ring

end Rotation

end Kpz.Profile.UniformColour.Certificate.Square

