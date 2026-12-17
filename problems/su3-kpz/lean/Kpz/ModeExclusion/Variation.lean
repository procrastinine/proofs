import Kpz.ModeExclusion.WeakDensity

/-!
# Fluctuations of Brownian quadratic variation

Group p disjoint standardized increments. The centered sum of their
squares, normalized by √p, has variance two and fourth moment at
most sixty. Both bounds are independent of the mesh.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


lemma double_holder (p : ℝ≥0∞) : ENNReal.HolderTriple (2*p) (2*p) p :=
  ⟨by rw [← two_mul,ENNReal.mul_inv (by simp) (by simp),
    ENNReal.mul_inv_cancel_left (by simp) (by simp)]⟩

namespace Normal

variable (h : HasLaw X (gaussianReal 0 1) μ)
include h

lemma square_centered : Centered μ (square 1 ∘ X) := by
  let _ : ENNReal.HolderTriple 8 8 4 := by convert double_holder 4 using 1 <;> norm_num
  have hm : MemLp X 8 μ := finite h (by norm_num)
  have he : square 1 ∘ X = X * X - fun _ => 1 := by ext; simp [square,sq]
  refine ⟨?_,by simpa only [Function.comp_apply,NNReal.coe_one] using square_center h⟩
  rw [he]
  exact (hm.mul hm).sub (memLp_const _)

lemma square_fourth : raw μ (square 1 ∘ X) 4 = 60 := by
  have e (ω) : (square 1 ∘ X) ω ^ 4 =
      X ω^8 - 4*X ω^6 + 6*X ω^4 - 4*X ω^2 + 1 := by
    simp only [Function.comp_apply,square]
    ring
  have h₈ := pow_integrable (n:=8) (finite h (by simp)) (by decide)
  have h₆ := (pow_integrable (n:=6) (finite h (by simp)) (by decide)).const_mul (4:ℝ)
  have h₄ := (raw4_integrable (centered h).fourth).const_mul (6:ℝ)
  have h₂ := (first_lp h).integrable_sq.const_mul (4:ℝ)
  simp only [raw,e]
  rw [integral_add (((h₈.sub' h₆).fun_add h₄).sub' h₂) (integrable_const _),
    integral_sub ((h₈.sub' h₆).fun_add h₄) h₂,integral_add (h₈.sub' h₆) h₄,
    integral_sub h₈ h₆,integral_const_mul,integral_const_mul,integral_const_mul]
  change raw μ X 8 - 4*raw μ X 6 + 6*raw μ X 4 - 4*raw μ X 2 + _ = _
  rw [eighth h,sixth h,fourth h,second h]
  norm_num

lemma square_cumulant : cumulant μ (square 1 ∘ X) = 48 := by
  have h₂ : raw μ (square 1 ∘ X) 2 = 2 := by simpa using square_second h
  rw [cumulant,square_fourth h,h₂]
  norm_num

end Normal

variable {p q : ℕ} {G : Fin p → Ω → ℝ}

structure Standard (μ : Measure Ω) {p : ℕ} (G : Fin p → Ω → ℝ) : Prop where
  normal : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ
  independent : iIndepFun G μ

def variation {p : ℕ} (G : Fin p → Ω → ℝ) : Ω → ℝ :=
  (Real.sqrt p)⁻¹ • ∑ i, square 1 ∘ G i

namespace Standard

variable (h : Standard μ G)
include h

theorem centered : Centered μ (variation G) :=
  (centered_sum (fun i => Normal.square_centered (h.normal i)) univ).scale _

theorem moments :
    raw μ (variation G) 2 ≤ 2 ∧ raw μ (variation G) 4 ≤ 60 := by
  have hi : iIndepFun (fun i => square 1 ∘ G i) μ :=
    h.independent.comp _ (fun _ => by unfold square; fun_prop)
  obtain ⟨h₁,h₂⟩ := independent_sum (fun i => Normal.square_centered (h.normal i)) hi univ
  have he (i : Fin p) : raw μ (square 1 ∘ G i) 2 = 2 := by simpa using Normal.square_second (h.normal i)
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  simp only [Normal.square_cumulant (h.normal _),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h₂
  have hv : raw μ (variation G) 2 ≤ 2 := by
    rw [variation,raw_scale,h₁,inv_pow,Real.sq_sqrt (by positivity)]
    by_cases hp : p = 0
    · simp [hp]
    · rw [inv_mul_cancel_left₀ (by exact_mod_cast hp : (p:ℝ) ≠ 0)]
  have hk : cumulant μ (variation G) ≤ 48 := by
    rw [variation,cumulant_scale,h₂,show 4 = 2*2 by decide,pow_mul,inv_pow,
      Real.sq_sqrt (by positivity),inv_pow,← div_eq_inv_mul]
    by_cases hp : p = 0
    · simp [hp]
    · have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  refine ⟨hv,?_⟩
  rw [cumulant] at hk
  nlinarith [raw_nonnegative (μ:=μ) (X:=variation G) (by decide : Even 2)]

end Standard

/-- A centered variable with fourth moment at most that of one
normalized Gaussian square. -/
structure SquareBound (μ : Measure Ω) (X : Ω → ℝ) : Prop extends Centered μ X where
  bound : raw μ X 4 ≤ 60

lemma Standard.control (h : Standard μ G) : SquareBound μ (variation G) :=
  ⟨h.centered,h.moments.2⟩

namespace SquareBound

variable (h : SquareBound μ X) (k : SquareBound μ Y)
include h

omit [IsProbabilityMeasure μ] in
lemma lift {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {e : Ω' → Ω}
    (he : MeasurePreserving e ν μ) : SquareBound ν (X ∘ e) := by
  have hx : HasLaw X (μ.map X) μ := ⟨h.fourth.aemeasurable,rfl⟩
  have hi := (hx.comp he.hasLaw).identDistrib hx
  exact ⟨⟨h.fourth.comp_measurePreserving he,hi.integral_eq.trans h.mean⟩,
    le_trans (hi.comp (by fun_prop : Measurable fun x : ℝ => x^4)).integral_eq.le h.bound⟩

include k

omit [IsProbabilityMeasure μ] in
lemma product_lp :
    MemLp (X * Y) 2 μ := by
  let _ : ENNReal.HolderTriple 4 4 2 := by convert double_holder 2 using 1 <;> norm_num
  exact h.fourth.mul k.fourth

omit [IsProbabilityMeasure μ] in
lemma product_second :
    raw μ (X * Y) 2 ≤ 60 := by
  have hu : raw μ (X * Y) 2 ≤
      (raw μ (X) 4 + raw μ (Y) 4) / 2 := by
    rw [raw,raw,raw,← integral_add (raw4_integrable h.fourth)
      (raw4_integrable k.fourth),← integral_div]
    refine integral_mono (h.product_lp k).integrable_sq
      (((raw4_integrable h.fourth).fun_add
        (raw4_integrable k.fourth)).div_const 2) (fun ω => ?_)
    simp only [Pi.mul_apply]
    nlinarith [sq_nonneg ((X ω)^2 - (Y ω)^2)]
  linarith [h.bound,k.bound]

end SquareBound
end Kpz.ModeExclusion
