import Kpz.ModeExclusion.WhiteNoise

/-!
# The first three Hermite polynomials of a normalized spin block

The static white-noise law gives all the constants in the spatial
estimate. The expansion into cross covariances is valid for an
arbitrary coupling of two such snapshots.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}

def square (r t : ℝ) := t^2 - r

def cubic (r t : ℝ) := t^3 - 3*r*t

/-- A common variance bound for all three observables. -/
def budget (r : ℝ) := r + 2*r^2 + 6*r^3

lemma budget_nonneg (r : ℝ≥0) : 0 ≤ budget r := by unfold budget; positivity

namespace Normal
variable (h : HasLaw X (gaussianReal 0 r) μ)
include h

omit [IsProbabilityMeasure μ] in
lemma first_lp : MemLp X 2 μ := finite h (by norm_num)

lemma square_lp : MemLp (square r ∘ X) 2 μ := by
  have h₂ := (memLp_two_iff_integrable_sq
    ((h.aemeasurable.pow_const 2).aestronglyMeasurable)).mpr
      (by simpa only [← pow_mul] using raw4_integrable (centered h).fourth)
  exact h₂.sub (memLp_const (r:ℝ))

omit [IsProbabilityMeasure μ] in
lemma cubic_lp : MemLp (cubic r ∘ X) 2 μ := by
  have h₃ := (memLp_two_iff_integrable_sq
    ((h.aemeasurable.pow_const 3).aestronglyMeasurable)).mpr
      (by simpa only [← pow_mul] using pow_integrable (n:=6) (finite h (by simp)) (by decide))
  exact h₃.sub ((first_lp h).const_mul (3*r))

lemma square_center : ∫ ω, square r (X ω) ∂μ = 0 := by
  rw [show (fun ω => square r (X ω)) = (fun ω => X ω^2 - (r:ℝ)) by rfl,
    integral_sub (first_lp h).integrable_sq (integrable_const _)]
  change raw μ X 2 - _ = _
  simp [second h]

lemma cubic_center : ∫ ω, cubic r (X ω) ∂μ = 0 := by
  unfold cubic
  rw [integral_sub (pow_integrable (n:=3) (finite h (by simp)) (by decide))
    ((centered h).integrable.const_mul _), integral_const_mul]
  change raw μ X 3 - _ = _
  rw [third h,(centered h).mean,mul_zero,sub_self]

lemma square_product (k : HasLaw Y (gaussianReal 0 r) μ) :
    (∫ ω, square r (X ω) * square r (Y ω) ∂μ) = joint μ X Y 2 2 - (r:ℝ)^2 := by
  have e (ω) : square r (X ω) * square r (Y ω) =
      X ω^2 * Y ω^2 - (r:ℝ)*X ω^2 - (r:ℝ)*Y ω^2 + (r:ℝ)^2 := by
    unfold square
    ring
  have h₁ := mixed4 (centered h).fourth (centered k).fourth (by decide : 2+2 ≤ 4)
  have h₂ := (first_lp h).integrable_sq.const_mul (r:ℝ)
  have h₃ := (first_lp k).integrable_sq.const_mul (r:ℝ)
  simp only [e]
  rw [integral_add ((h₁.sub' h₂).sub' h₃) (integrable_const _),
    integral_sub (h₁.sub' h₂) h₃,integral_sub h₁ h₂,integral_const_mul,integral_const_mul]
  change joint μ X Y 2 2 - (r:ℝ) * raw μ X 2 - (r:ℝ)*raw μ Y 2 + _ = _
  rw [second h,second k]
  simp
  ring

lemma cubic_first (k : HasLaw Y (gaussianReal 0 r) μ) :
    (∫ ω, cubic r (X ω) * Y ω ∂μ) =
      joint μ X Y 3 1 - 3*(r:ℝ) * joint μ X Y 1 1 := by
  have e (ω) : cubic r (X ω) * Y ω =
      X ω^3 * Y ω^1 - 3*(r:ℝ)*(X ω^1 * Y ω^1) := by
    unfold cubic
    ring
  simp only [e,joint]
  rw [integral_sub (mixed4 (centered h).fourth (centered k).fourth (by decide : 3+1 ≤ 4))
    ((mixed4 (centered h).fourth (centered k).fourth (by decide : 1+1 ≤ 4)).const_mul _),
    integral_const_mul]

lemma square_second : raw μ (square r ∘ X) 2 = 2 * (r:ℝ)^2 := by
  have e : joint μ X X 2 2 = raw μ X 4 := by
    simp only [joint,raw,← pow_add]
  have he := square_product h h
  rw [e,fourth h] at he
  simpa only [raw,Function.comp_apply,sq] using he.trans (by ring : _ = 2 * (r:ℝ)^2)

lemma cubic_second : raw μ (cubic r ∘ X) 2 = 6 * (r:ℝ)^3 := by
  have e (ω) : (cubic r ∘ X) ω ^ 2 =
      X ω^6 - 6*(r:ℝ)*X ω^4 + (9*(r:ℝ)^2)*X ω^2 := by
    simp only [Function.comp_apply,cubic]
    ring
  have h₁ := pow_integrable (n:=6) (finite h (by simp)) (by decide)
  have h₂ := (raw4_integrable (centered h).fourth).const_mul (6*(r:ℝ))
  have h₃ := (first_lp h).integrable_sq.const_mul (9*(r:ℝ)^2)
  simp only [raw,e]
  rw [integral_add (h₁.sub' h₂) h₃,integral_sub h₁ h₂,integral_const_mul,integral_const_mul]
  change raw μ X 6 - 6*(r:ℝ)*raw μ X 4 + (9*(r:ℝ)^2)*raw μ X 2 = _
  rw [sixth h,fourth h,second h]
  ring

theorem change_cumulant (k : HasLaw Y (gaussianReal 0 r) μ) :
    cumulant μ (X-Y) =
      6*(∫ ω, square r (X ω) * square r (Y ω) ∂μ) -
      4*(∫ ω, cubic r (X ω) * Y ω ∂μ) -
      4*(∫ ω, X ω * cubic r (Y ω) ∂μ) -
      12*(∫ ω, X ω * Y ω ∂μ)^2 := by
  have ev : (∫ ω, X ω * cubic r (Y ω) ∂μ) =
      joint μ (X) (Y) 1 3 - 3*(r:ℝ)*joint μ (X) (Y) 1 1 := by
    simpa only [joint,mul_comm] using Normal.cubic_first k h
  have ez : (∫ ω, X ω * Y ω ∂μ) = joint μ (X) (Y) 1 1 := by simp [joint]
  rw [cumulant_difference (Normal.centered h).fourth (Normal.centered k).fourth
    (Normal.second h) (Normal.second k) (Normal.fourth h) (Normal.fourth k)]
  rw [Normal.square_product h k,
    Normal.cubic_first h k,ev,ez]

end Normal

namespace WhiteNoise

variable {Z W : ℝ → Ω → ℝ} (hz : WhiteNoise μ Z r) (hw : WhiteNoise μ W r)

def triple (hz : WhiteNoise μ Z r) : Triple (Lp ℝ 2 μ) r (budget r) where
  Z x := (Normal.first_lp (hz.marginal x)).toLp _
  Q x := (Normal.square_lp (hz.marginal x)).toLp _
  U x := (Normal.cubic_lp (hz.marginal x)).toLp _
  first := hz.observable continuous_id (fun x => Normal.first_lp (hz.marginal x))
    (fun x => (Normal.centered (hz.marginal x)).mean) (fun x => by
      change raw μ (Z x) 2 ≤ budget r
      rw [Normal.second (hz.marginal x),budget]
      linarith [sq_nonneg (r:ℝ),show 0 ≤ (r:ℝ)^3 by positivity])
  second := hz.observable (φ:=square r) (by unfold square;fun_prop)
    (fun x => Normal.square_lp (hz.marginal x))
    (fun x => Normal.square_center (hz.marginal x)) (fun x => by
      rw [Normal.square_second (hz.marginal x),budget]
      linarith [r.coe_nonneg,show 0 ≤ (r:ℝ)^3 by positivity])
  third := hz.observable (φ:=cubic r) (by unfold cubic;fun_prop)
    (fun x => Normal.cubic_lp (hz.marginal x))
    (fun x => Normal.cubic_center (hz.marginal x)) (fun x => by
      rw [Normal.cubic_second (hz.marginal x),budget]
      linarith [r.coe_nonneg,sq_nonneg (r:ℝ)])

theorem components {f : ℝ → ℝ}
    (he : ∀ x y, f (x-y) = cumulant μ (Z x - W y)) :
    Components f hz.triple hw.triple := by
  intro x y
  have h := hz.marginal x
  have k := hw.marginal y
  rw [he,Normal.change_cumulant h k]
  simp only [triple,inner_cast,Function.comp_apply]

end WhiteNoise
end Kpz.ModeExclusion
