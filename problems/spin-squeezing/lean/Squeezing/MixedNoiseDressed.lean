module

public import Squeezing.MixedNoiseFiber

@[expose] public section

/-!
# Acting on the dressed state before tracing out the field

A diagonal operation on the outgoing spin commutes through the
conditional gauge on the field. This holds also with independent
binary rotations on the two sides of the evolution. In a fixed
momentum fiber only the common angle survives the partial trace.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Mixed FieldRotation
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N} {Φ : Op N → Op N}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The spin output transforms by conjugation under a diagonal operation. -/
def Covariant (Φ : Op N → Op N) : Prop :=
  ∀ (f : Config N → ℂ) (V : Op N), Φ (diagonal f * V) = evolve (diagonal f) (Φ V)

theorem diagonal_element (f : Config N → ℂ) (V : Op N) (x y : Config N) :
    element (diagonal f * V) x y = f x * element V x y := by
  rw [element_apply,element_apply]
  rfl

theorem dressed_diagonal (G : Config N → E ≃ₗᵢ[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) (v : E)
    (f : Config N → ℂ) (V : Op N) (x : Config N) :
    dressed G U v (diagonal f * V) x = f x • dressed G U v V x := by
  simp only [dressed,diagonal_element,mul_assoc,←smul_smul,←Finset.smul_sum,map_smul]

theorem dressed_covariant (G : Config N → E ≃ₗᵢ[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) (v : E) :
    Covariant (fun V => partialTrace (dressed G U v V)) := by
  intro f V
  apply element_ext
  intro x y
  rw [partial_element,evolve_diagonal,partial_element,dressed_diagonal,dressed_diagonal,
    inner_smul_left,inner_smul_right]
  rw [mul_left_comm,←mul_assoc]
  rfl

theorem binary_diagonal (b : Config N) (θ : ℝ) (f : Config N → ℂ) :
    Commute (binaryRotation θ b) (diagonal f) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  change Mixed.phase _ _ x * (f x * v x) = f x * (Mixed.phase _ _ x * v x)
  ring

theorem Covariant.signs (h : Covariant Φ) (θ η : ℝ) :
    Covariant (fun V => withSigns Φ V θ η) := by
  intro f V
  have he (b c : Config N) :
      Φ (binaryRotation η c * (diagonal f * V) * binaryRotation θ b) =
      evolve (diagonal f) (Φ (binaryRotation η c * V * binaryRotation θ b)) := by
    rw [←mul_assoc,(binary_diagonal _ _ _).eq,mul_assoc,mul_assoc,h,mul_assoc]
  simp only [withSigns,he,uniform_evolve]

theorem scalar_rotation {z : ℂ} (hz : ‖z‖ = 1) (θ : ℝ) (A : Op N) :
    evolve (diagonal (fun x => z * FieldRotation.phase θ x)) A = evolve (rot θ) A := by
  apply element_ext
  intro x y
  have he : z * star z = 1 := by
    rw [Complex.star_def,mul_comm,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz]
    norm_num
  rw [rot,evolve_diagonal,evolve_diagonal,star_mul]
  linear_combination FieldRotation.phase θ x * star (FieldRotation.phase θ y) * element A x y * he

theorem Covariant.fiber (h : Covariant Φ) (hz : Commute K (jz N)) (α g P t : ℝ) :
    Φ (propagator (fiber K α g P) t) =
      evolve (rot (2*t*α*g*P)) (Φ (propagator (K + ((α*g^2:ℝ):ℂ) • (jz N)^2) t)) := by
  rw [fiber_evolution hz,h,scalar_rotation (phaseFactor_norm _ _ _)]

end Squeezing.MixedNoise
