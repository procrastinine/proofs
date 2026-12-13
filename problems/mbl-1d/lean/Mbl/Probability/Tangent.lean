module

public import Mbl.Probability.Response

/-!
# A mixed second derivative estimate for Hermitian pencils

The tangent equation suffices. In particular, at a crossing any normalized
state and any solution of the linearized eigenvalue equation may be used.
There is no need to choose a phase or to normalize the derivative.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

variable {ι : Type*} [Fintype ι]

/-- A state of H and a solution of the eigenvalue equation linearized in
direction B. -/
structure Tangent (H B : Matrix ι ι ℂ) extends State H where
  rate : ℝ
  w : ι → ℂ
  tangent : H *ᵥ w = (energy : ℂ) • w + (rate : ℂ) • vec - B *ᵥ vec

namespace Tangent

variable {H B : Matrix ι ι ℂ} (p : Tangent H B)

/-- The second response, independent of a multiple of the original state
added to w. -/
def mixed (V : Matrix ι ι ℂ) :=
  elem p.w V p.vec + elem p.vec V p.w -
    elem p.vec V p.vec * (star p.w ⬝ᵥ p.vec + star p.vec ⬝ᵥ p.w)

lemma left (hH : H.IsHermitian) (hB : B.IsHermitian) (y : ι → ℂ) :
    elem p.w H y = (p.energy : ℂ) * (star p.w ⬝ᵥ y) +
      (p.rate : ℂ) * (star p.vec ⬝ᵥ y) - elem p.vec B y := by
  have hw := star_mulVec H p.w
  rw [hH.eq, p.tangent, star_sub, star_add, star_smul, star_smul, star_mulVec, hB.eq] at hw
  simp only [Complex.star_def, Complex.conj_ofReal] at hw
  rw [elem, dotProduct_mulVec, ← hw, sub_dotProduct, add_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, elem, dotProduct_mulVec]

lemma right (x : ι → ℂ) :
    elem x H p.w = (p.energy : ℂ) * (star x ⬝ᵥ p.w) +
      (p.rate : ℂ) * (star x ⬝ᵥ p.vec) - elem x B p.vec := by
  rw [elem, p.tangent, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, elem]

lemma rate_eq (hH : H.IsHermitian) : (p.rate : ℂ) = elem p.vec B p.vec := by
  have h := p.right p.vec
  rw [p.toState.elem_left hH, p.unit, mul_one] at h
  linear_combination -h

variable {A V : Matrix ι ι ℂ}

private lemma line (x y : ι → ℂ) (s t : ℝ) :
    ((s - t : ℝ) : ℂ) * elem x V y =
      elem x (A + (s : ℂ) • V) y - elem x (A + (t : ℂ) • V) y := by
  simp only [elem, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.ofReal_sub]
  ring

variable {X : Type*} (s : X → ℝ) (p : ∀ x, Tangent (A + (s x : ℂ) • V) B)

/-- The overlap and the matrix element of V satisfy the two response
identities on any collection of samples. -/
def response (hA : A.IsHermitian) (hV : V.IsHermitian) (hB : B.IsHermitian) :
    Response ℂ s (fun x => (p x).energy) (fun x => (p x).rate) (2 * Fintype.card ι) where
  R x y := star (p x).vec ⬝ᵥ (p y).vec
  M x y := elem (p x).vec V (p y).vec
  S x y := star (p x).w ⬝ᵥ (p y).vec + star (p x).vec ⬝ᵥ (p y).w
  N x y := elem (p x).w V (p y).vec + elem (p x).vec V (p y).w
  unit x := (p x).unit
  bound x y := (p x).toState.overlap_le_one (p y).toState
  energy x y := by
    erw [line (A := A), (p x).toState.elem_left
      (hA.add (hV.smul (k := (s x : ℂ)) (by simp [IsSelfAdjoint]))),
      (p y).toState.elem_right, RCLike.ofReal_sub, sub_mul]
    rfl
  rate x y := by
    have h := hA.add (hV.smul (k := (s x : ℂ)) (by simp [IsSelfAdjoint]))
    erw [mul_add, line (A := A), line (A := A), (p x).left h hB, (p y).toState.elem_right,
      (p x).toState.elem_left h, (p y).right, RCLike.ofReal_sub, RCLike.ofReal_sub]
    simp only [show RCLike.ofReal (K := ℂ) = Complex.ofReal from rfl]
    ring
  rankR := (KernelRank.of_dot (fun x => star (p x).vec) (fun y => (p y).vec)
    (fun _ _ => rfl)).mono (by omega)
  rankM := (KernelRank.of_dot (fun x => star (p x).vec) (fun y => V *ᵥ (p y).vec)
    (fun _ _ => rfl)).mono (by omega)
  rankS := by
    rw [two_mul]
    exact (KernelRank.of_dot (fun x => star (p x).w) (fun y => (p y).vec)
      (fun _ _ => rfl)).add (KernelRank.of_dot (fun x => star (p x).vec)
        (fun y => (p y).w) (fun _ _ => rfl))
  rankN := by
    rw [two_mul]
    exact (KernelRank.of_dot (fun x => star (p x).w) (fun y => V *ᵥ (p y).vec)
      (fun _ _ => rfl)).add (KernelRank.of_dot (fun x => star (p x).vec)
        (fun y => V *ᵥ (p y).w) (fun _ _ => rfl))

end Tangent

/-- The derivative test holds simultaneously for every level and every
solution of its tangent equation, with one parameter and two directions. -/
theorem affine_tangent_measure (A V B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (hB : B.IsHermitian)
    {μ : Measure ℝ} {q : ℝ → ℝ≥0∞} (hμ : IntervalBound μ q)
    (c : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {s : ℝ | ∃ p : Tangent (A + (s : ℂ) • V) B, |p.rate - c| ≤ δ ∧ η ≤ ‖p.mixed V‖} ≤
      16 * (Fintype.card ι : ℝ≥0∞) ^ 2 * q (8 * δ / η) := by
  let X := Σ s : ℝ, Tangent (A + (s : ℂ) • V) B
  let P := Tangent.response (fun x : X => x.1) (fun x => x.2) hA hV hB
  have he (x : X) : P.second x x = x.2.mixed V := by
    rw [Response.second, P.unit, mul_one]
    rfl
  have h := P.derivative_measure hμ c hδ hη
  refine le_trans (measure_mono ?_) (h.trans_eq ?_)
  · rintro s ⟨p, hg, hv⟩
    exact ⟨⟨s, p⟩, ⟨hg, by rw [he]; exact hv⟩, rfl⟩
  · push_cast
    ring

end Mbl.Probability
