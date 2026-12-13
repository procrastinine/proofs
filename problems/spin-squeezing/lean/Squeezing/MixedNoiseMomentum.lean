module

public import Squeezing.MixedNoiseDressed

@[expose] public section

/-!
# Independent Gaussian momentum with extensive variance

For a rotor whose momentum has variance $sN$, integrating the actual
dressed spin outputs gives the common-angle channel. At fixed coupling
$g\ne0$ the noise strength is $4s/g^2$, independent of system size
and evolution time.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Exchange Mixed FieldRotation MeasureTheory ProbabilityTheory OAT
open scoped NNReal

variable {N n : ℕ} {K : Op N} {Φ : Op N → Op N} {g : ℝ}

def momentum (Φ : Op N → Op N) (K : Op N) (s : ℝ≥0) (α g t : ℝ) :=
  ∫ P, Φ (propagator (fiber K α g P) t) ∂gaussianReal 0 (s*N)

theorem gaussian_push (A : Op N) (k : ℝ) (ν : ℝ≥0) :
    (∫ P, evolve (rot (k*P)) A ∂gaussianReal 0 ν) =
      common (⟨k^2,sq_nonneg k⟩ * ν) A := by
  rw [common,←integral_map (μ:=gaussianReal 0 ν) (φ:=fun P => k*P)
    (f:=fun θ => evolve (rot θ) A)
    (by fun_prop) (rotation_continuous A).aestronglyMeasurable,
    gaussianReal_map_const_mul,mul_zero]
  rfl

theorem Covariant.average (h : Covariant Φ) (hz : Commute K (jz N))
    (s : ℝ≥0) (α g t : ℝ) :
    momentum Φ K s α g t =
      common (⟨(2*t*α*g)^2,sq_nonneg _⟩ * (s*N))
        (Φ (propagator (K + ((α*g^2:ℝ):ℂ) • (jz N)^2) t)) := by
  unfold momentum
  simp_rw [h.fiber hz]
  rw [gaussian_push]

theorem variance_momentum (n : ℕ) (s : ℝ≥0) (α t : ℝ) (hg : g ≠ 0) :
    (⟨(2*t*α*g)^2,sq_nonneg _⟩ * (s*(n+2:ℕ)) : ℝ≥0) =
      variance n (4*(s:ℝ)/g^2) (t*(α*g^2)) := by
  apply NNReal.eq
  rw [variance_eq _ (by positivity)]
  change (2*t*α*g)^2 * ((s:ℝ)*((n+2:ℕ):ℝ)) = _
  simp only [Nat.cast_add,Nat.cast_ofNat,particles]
  field_simp
  ring

theorem Covariant.sample {A : Op (n+2)} {Ψ : Op (n+2) → Op (n+2)}
    (hΨ : Covariant Ψ) (hz : Commute A (jz (n+2))) (s : ℝ≥0) (α t p : ℝ) (hg : g ≠ 0)
    (he : Ψ (propagator (A + ((α*g^2:ℝ):ℂ) • (jz (n+2))^2) t) =
      state (n+2) p (t*(α*g^2))) :
    momentum Ψ A s α g t = sample n p (t*(α*g^2)) (4*(s:ℝ)/g^2) := by
  rw [hΨ.average hz,he,variance_momentum _ _ _ _ hg,MixedNoise.sample]

end Squeezing.MixedNoise
