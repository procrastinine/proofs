module

public import Kpz.Profile.WaveSquareCorner
public import Kpz.Profile.WaveSquareEdgeRotation
public import Kpz.Profile.WaveSquareMean

/-!
# Colour rotations of a square on the Fourier circle

A rotation of the first input leaves the second input unchanged. The
triangular factorizations of the original and rotated loops then give
the exact coupling of their Cauchy projections.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur Square.Cauchy Disk Symbol

variable {n : ℕ} {A B : Disk.Table n} {μ : Measure (Disk.Table n)}

lemma apply_constant (U : Line.M n) :
    applyMatrix (colour Symbol U) = colour (Op Space) U := by
  ext i j : 1
  exact multiplier.commutes (U i j)

lemma value_constant (U : Line.M n) (x : Point) : value x (colour Symbol U) = U := by
  ext i j : 1
  rfl

lemma rotate_flag (hA : A.Factorization) (hB : B.Factorization)
    {U : Line.M n} (hu : U ∈ unitary (Line.M n))
    (he : Disk.Table.edge false false A =
      Disk.Table.spin U (Disk.Table.edge false false B)) :
    (edgeUnit A false false : Colours n (Op Space)) * colour (Op Space) U =
      colour (Op Space) U * (edgeUnit B false false : Colours n (Op Space)) := by
  rw [edgeUnit_val hA,edgeUnit_val hB,← apply_constant,← map_mul,← map_mul]
  apply congrArg applyMatrix
  apply ext_value
  intro x
  rw [map_mul,map_mul,value_constant]
  have h : Uᴴ * U = 1 := hu.1
  change Disk.Table.value (Disk.Table.edge false false A) (coordinate false x) * U =
    U * Disk.Table.value (Disk.Table.edge false false B) (coordinate false x)
  rw [he,Disk.Table.spin_value,Matrix.mul_assoc,h,Matrix.mul_one]

lemma fixed_flag (hA : A.Factorization) (hB : B.Factorization)
    (he : Disk.Table.edge true false A = Disk.Table.edge true false B) :
    (edgeUnit A true false)⁻¹ = (edgeUnit B true false)⁻¹ := by
  apply congrArg Inv.inv
  apply Units.ext
  rw [edgeUnit_val hA,edgeUnit_val hB]
  apply congrArg applyMatrix
  apply ext_value
  intro x
  exact congrArg (fun D => Disk.Table.value D (coordinate true x)) he

def rotor (K₀ : Op Space) (A : Disk.Table n) :=
  projection (block n (hardy K₀)) (loopUnit A)

theorem rotor_twists [IsProbabilityMeasure μ] {K₀ : Op Space}
    (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))
    (hf : ∀ᵐ A ∂μ, A.Factorization) (hi : Disk.Table.Starts μ)
    (hr : ∀ U : unitaryGroup (Fin n) ℂ, MeasurePreserving (Disk.Table.spin U.val)
      (μ.map (Disk.Table.edge false false)) (μ.map (Disk.Table.edge false false))) :
    Twists (rotor K₀) μ := by
  have ht : Rotations (fun A : Disk.Table n => edgeUnit A false false)
      (fun A => (edgeUnit A true false)⁻¹) μ := by
    intro U hu
    obtain ⟨σ,hσ,h⟩ := Disk.Table.turn_lift hf hi ⟨U,hu⟩ (hr _)
    refine ⟨σ,MeasurableEquiv.refl _,hσ,MeasurePreserving.id _,?_⟩
    filter_upwards [h,hf,hσ.quasiMeasurePreserving.ae hf] with A hA h₁ h₂
    exact ⟨rotate_flag h₂ h₁ hu hA.1,fixed_flag h₂ h₁ hA.2⟩
  exact (ht.turns (hardy_square hk) (hf.mono fun _ h => corner hk h)).twists

end Kpz.Profile.UniformColour.Certificate.Square.Circle
