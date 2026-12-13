module

public import Kpz.Profile.WaveSquareHardy

/-!
# Both triangular factorizations on the Fourier circle

Four invertible multipliers represent a factored square. Either ratio
gives the same operator, and the outgoing multipliers preserve the
appropriate half of the Fourier basis in both directions.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur Square.Cauchy Disk Symbol

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {n : ℕ} {A : Disk.Table n}

open scoped Classical in
def edgeUnit (A : Disk.Table n) (e o : Bool) : (Colours n (Op Space))ˣ :=
  if h : A.Factorization then
    ⟨applyMatrix (flag A e o),applyMatrix (dualFlag A e o),
     by rw [← map_mul,mul_eq_one_comm.mp (inverse_flag h e o),map_one],
     by rw [← map_mul,inverse_flag h,map_one]⟩
  else 1

lemma edgeUnit_val (h : A.Factorization) (e o : Bool) :
    ↑(edgeUnit A e o) = applyMatrix (flag A e o) := by
  rw [edgeUnit,dite_eq_left h]

lemma edgeUnit_inverse (h : A.Factorization) (e o : Bool) :
    ↑(edgeUnit A e o)⁻¹ = applyMatrix (dualFlag A e o) := by
  rw [edgeUnit,dite_eq_left h]
  rfl

def loopUnit (A : Disk.Table n) := (edgeUnit A true true)⁻¹ * edgeUnit A false false

lemma loopUnit_val (h : A.Factorization) : ↑(loopUnit A) = applyMatrix (wave A) := by
  rw [loopUnit,Units.val_mul,edgeUnit_inverse h,edgeUnit_val h,wave,map_mul]

lemma loopUnit_inverse (h : A.Factorization) : ↑(loopUnit A)⁻¹ = applyMatrix (dualWave A) := by
  rw [loopUnit,_root_.mul_inv_rev,inv_inv,Units.val_mul,edgeUnit_inverse h,edgeUnit_val h,dualWave,map_mul]

variable {K₀ : Op Space} (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i))

include hk

lemma edge_inside (h : A.Factorization) (o : Bool) :
    Inside (block n (hardy K₀)) (edgeUnit A false o) ∧
    Inside (block n (hardy K₀)) (↑(edgeUnit A false o)⁻¹) := by
  rw [edgeUnit_val h,edgeUnit_inverse h]
  constructor <;> apply inside_matrix hk <;> intro i j
  · refine ⟨fun z => A.read false o (near 1 z) i j,?_,fun _ => rfl⟩
    intro z
    exact h.direct false o (near_diff 1 (differentiableAt_id (x := z))) i j
  refine ⟨fun z => (A.read false o (conj (near 1 z)))ᴴ i j,?_,fun _ => rfl⟩
  intro z
  exact h.dual false o (near_diff 1 (differentiableAt_id (x := z))) i j

lemma edge_outside (h : A.Factorization) (o : Bool) :
    Outside (block n (hardy K₀)) (edgeUnit A true o) ∧
    Outside (block n (hardy K₀)) (↑(edgeUnit A true o)⁻¹) := by
  have he (x : Point) : coordinate true x = 1+(mode 1 x)⁻¹ := by simp [coordinate,far]
  rw [edgeUnit_val h,edgeUnit_inverse h]
  constructor <;> apply outside_matrix hk <;> intro i j
  · refine ⟨fun z => A.read true o (1+z) i j,?_,?_⟩
    · intro z
      exact h.direct true o ((differentiableAt_id (x := z)).const_add 1) i j
    intro x
    simp only [flag,of_apply,ContinuousMap.coe_mk,he]
  refine ⟨fun z => (A.read true o (conj (1+z)))ᴴ i j,?_,?_⟩
  · intro z
    exact h.dual true o ((differentiableAt_id (x := z)).const_add 1) i j
  intro x
  simp only [dualFlag,of_apply,ContinuousMap.coe_mk,he]

theorem corner (h : A.Factorization) :
    Corner (block n (hardy K₀)) (loopUnit A)
      (edgeUnit A false false) (edgeUnit A true false)⁻¹ := by
  refine ⟨(edgeUnit A true true)⁻¹,edgeUnit A false true,rfl,?_,
    (edge_outside hk h _).2,by rw [inv_inv]; exact (edge_outside hk h _).1,
    edge_inside hk h _⟩
  apply Units.ext
  rw [loopUnit_val h,wave_other h,map_mul,Units.val_mul,edgeUnit_val h,edgeUnit_inverse h]

end Kpz.Profile.UniformColour.Certificate.Square.Circle

