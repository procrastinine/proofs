module

public import Kpz.Profile.WaveSquareMarginal
public import Kpz.Profile.WaveUniformProjections

/-!
# Inverse projections at changes of basis

A block of the change of basis has prescribed coordinates in the old
frame and its columns belong to the new image plane. These two identities
make it the inverse of the projection between the two planes. The Haar
law of the projection then determines all the deletion laws used to
control the stretches.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n k t : ℕ}

theorem Projection.of_coordinates {X E M : Matrix (Fin n) (Fin k) ℂ}
    (hm : Mᴴ * M = 1) (he : Eᴴ * X = 1)
    (hs : ∃ H : SquareMatrix k, X = M * H) : Projection X (Eᴴ * M) := by
  obtain ⟨H,rfl⟩ := hs
  rw [← Matrix.mul_assoc] at he
  have hi : H * (Eᴴ * M) = 1 := mul_eq_one_comm.mp he
  rw [Projection,Matrix.mul_assoc,hi,Matrix.mul_one,hm]

namespace Groups

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
  {P : Groups n t} {A : Ξ → SquareMatrix n}
  {B : ∀ b, Ξ → SquareMatrix (P.width b)}

theorem ProjectionLaw.of_haar
    (hp : ∀ᵐ ξ ∂ν, ∀ b, Projection (A ξ * P.embed b) (B b ξ))
    (hl : ∀ b, ∃ d, P.width b ≤ d ∧ d ≤ n ∧ Square.Rotation.Marginal ν (B b) d) :
    ProjectionLaw P ν A B := by
  refine ⟨hp,?_⟩
  intro b j hj i
  obtain ⟨d,hd,hn,h⟩ := hl b
  exact ⟨_,by omega,h.retained hd j hj i⟩

theorem ProjectionLaw.of_images
    (E M : ∀ b, Ξ → Matrix (Fin n) (Fin (P.width b)) ℂ)
    (hp : ∀ᵐ ξ ∂ν, ∀ b, (M b ξ)ᴴ * M b ξ = 1 ∧
      (E b ξ)ᴴ * (A ξ * P.embed b) = 1 ∧
      ∃ H : SquareMatrix (P.width b), A ξ * P.embed b = M b ξ * H)
    (hl : ∀ b, ∃ d, P.width b ≤ d ∧ d ≤ n ∧
      Square.Rotation.Marginal ν (fun ξ => (E b ξ)ᴴ * M b ξ) d) :
    ProjectionLaw P ν A (fun b ξ => (E b ξ)ᴴ * M b ξ) := by
  apply of_haar _ hl
  filter_upwards [hp] with ξ h
  exact fun b => Projection.of_coordinates (h b).1 (h b).2.1 (h b).2.2

end Groups

end Kpz.Profile.UniformColour.Certificate.Angular
