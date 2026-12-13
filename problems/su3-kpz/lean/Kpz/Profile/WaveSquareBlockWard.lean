module

public import Kpz.Profile.WaveSquareWard
public import Kpz.Profile.WaveSquareSpan

/-!
# Vanishing of the mixed entries of two complementary projections

Rotations in the colour coordinates suffice to determine the second
moment of the normalized partial trace.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {n : ℕ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Colours n R}

def colour (R : Type*) [NormedRing R] [NormedAlgebra ℂ R] :
    Line.M n →ₐ[ℂ] Colours n R := (Algebra.ofId ℂ R).mapMatrix

def select (i j : Fin n) : Colours n R →L[ℂ] R :=
  LinearMap.mkContinuous
    ({ toFun := fun B : Colours n R => B i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Colours n R →ₗ[ℂ] R)
    1 (fun B => by rw [one_mul]; exact Matrix.norm_apply_le_linfty_opNorm B _ _)

lemma select_unit (i j : Fin n) (B C : Colours n R) :
    select i j (B * colour R (unitEntry i j) * C) = B i i * C j j := by
  have hp : colour R (unitEntry i j) = Matrix.single i j (1:R) := by
    change (Matrix.single i j (1:ℂ)).map (Algebra.ofId ℂ R) = _
    rw [Matrix.map_single,map_one]
  rw [hp]
  change (_ * C) i j = _
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same,mul_one]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk,zero_mul]
  simp

variable [IsFiniteMeasure μ]

def wardMap (h : Moments A μ) : Line.M n →ₗ[ℂ] Colours n R where
  toFun P := ∫ ω, A ω * colour R P * (1 - A ω) ∂μ
  map_add' P Q := by
    simp only [map_add,mul_add,add_mul,integral_add (h.product _) (h.product _)]
  map_smul' c P := by
    simp only [map_smul,mul_smul_comm,smul_mul_assoc,integral_smul,RingHom.id_apply]

def Twists (A : Ω → Colours n R) (μ : Measure Ω) : Prop :=
  ∀ P : Line.M n, P.IsHermitian → P * P = P → Coupled A (colour R P) μ

theorem Twists.unit_average (ht : Twists A μ) (h : Moments A μ) (i j : Fin n) :
    (∫ ω, A ω * colour R (unitEntry i j) * (1 - A ω) ∂μ) = 0 :=
  separate (wardMap h) (fun P hp hq => (ht P hp hq).ward h) i j

theorem diagonal_product (h : Moments A μ) (i j : Fin n) :
    Integrable (fun ω => A ω i i * (1 - A ω) j j) μ := by
  have hp : Integrable (fun ω => select i j
      (A ω * colour R (unitEntry i j) * (1 - A ω))) μ :=
    (select i j).integrable_comp (h.product (colour R (unitEntry i j)))
  simpa only [select_unit] using hp

variable [CompleteSpace R]

omit [NormedAlgebra ℂ R] in
lemma complete_colours :
    @CompleteSpace (Colours n R) (inferInstance : NormedAddCommGroup (Colours n R)).toUniformSpace := by
  exact (inferInstance : CompleteSpace (Colours n R))

theorem Twists.pair (ht : Twists A μ) (h : Moments A μ) (i j : Fin n) :
    (∫ ω, A ω i i * (1 - A ω) j j ∂μ) = 0 := by
  let _ := complete_colours (n:=n) (R:=R)
  have hp : (∫ ω, select i j (A ω * colour R (unitEntry i j) * (1-A ω)) ∂μ) =
      select i j (∫ ω, A ω * colour R (unitEntry i j) * (1-A ω) ∂μ) :=
    (select i j).integral_comp_comm (h.product (colour R (unitEntry i j)))
  rw [ht.unit_average h i j,map_zero] at hp
  simp_rw [select_unit] at hp
  exact hp

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
