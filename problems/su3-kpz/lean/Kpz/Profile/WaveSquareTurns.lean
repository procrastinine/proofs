module

public import Kpz.Profile.WaveSquareMean

/-!
# The two input symmetries give the two triangular ratios

Conjugating both inputs or just the second input preserves their
joint distribution. The same conjugated second input is present in
both samples. On the other pair of paths a constant unitary relates
the first inputs. The output matrices need not be compared in law.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {p : R} {n : ℕ}

/-- The two factorizations of the corner matrix. The outputs extend
on opposite sides of the circle. -/
def Corner (p : R) (W P Q : Rˣ) : Prop :=
  ∃ X Y : Rˣ, W = X * P ∧ W = Y * Q ∧
    Outside p (X:R) ∧ Outside p (↑X⁻¹:R) ∧
    Inside p (Y:R) ∧ Inside p (↑Y⁻¹:R)

omit [NormedAlgebra ℂ R] in
lemma Corner.ratios {W W' P P' Q Q' : Rˣ} {U : R} (h : Corner p W P Q)
    (h' : Corner p W' P' Q') (hU : Outside p U) (hp : (P:R)*U=U*(P':R)) (hq : Q=Q') :
    Inside p (↑W * ↑W'⁻¹) ∧ Outside p (↑W * U * ↑W'⁻¹) := by
  obtain ⟨X,Y,h₁,h₂,h₃,-,h₅,-⟩ := h
  obtain ⟨Z,V,h₆,h₇,-,h₈,-,h₉⟩ := h'
  constructor
  · rw [h₂,h₇,hq,mul_inv_rev,Units.val_mul,Units.val_mul,mul_assoc,Units.mul_inv_cancel_left]
    exact h₅.mul h₉
  rw [h₁,h₆,mul_inv_rev,Units.val_mul,Units.val_mul,mul_assoc _ (P:R) U,hp,
    mul_assoc (X:R),mul_assoc U,Units.mul_inv_cancel_left]
  exact h₃.mul (hU.mul h₈)

lemma constant_commutes (p : R) (U : Line.M n) :
    block n p * colour R U = colour R U * block n p := by
  ext i j : 1
  rw [block_left,block_right]
  exact (Algebra.commutes (U i j) p).symm

lemma constant_outside (hp : p*p=p) (U : Line.M n) :
    Outside (block n p) (colour R U) := by
  unfold Outside
  rw [constant_commutes,mul_assoc,mul_sub,mul_one,← map_mul,hp,sub_self,mul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W P Q : Ω → (Colours n R)ˣ}

def Rotations (P Q : Ω → (Colours n R)ˣ) (μ : Measure Ω) : Prop :=
  ∀ U : Line.M n, U ∈ unitary (Line.M n) →
    ∃ σ τ : Ω ≃ᵐ Ω, MeasurePreserving σ μ μ ∧ MeasurePreserving τ μ μ ∧
      ∀ᵐ ω ∂μ, ↑(P (σ ω)) * colour R U = colour R U * ↑(P (τ ω)) ∧ Q (σ ω) = Q (τ ω)

theorem Rotations.turns (hr : Rotations P Q μ) (hp : p*p=p)
    (hc : ∀ᵐ ω ∂μ, Corner (block n p) (W ω) (P ω) (Q ω)) :
    Turns (block n p) W μ := by
  intro U hU
  obtain ⟨σ,τ,hs,ht,h⟩ := hr U hU
  refine ⟨σ,τ,hs,ht,?_⟩
  filter_upwards [h,hs.quasiMeasurePreserving.ae hc,ht.quasiMeasurePreserving.ae hc]
    with ω hω hva hvb
  exact hva.ratios hvb (constant_outside hp U) hω.1 hω.2

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
