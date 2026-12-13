module

public import Squeezing.FieldGroundComparison

@[expose] public section

/-!
# Selection and converse under quadratic form comparison

The upper estimate combines the trial-state magnetization with the
charge bound. Conversely, a successful field must be small, because
the comparison limits the energy available for transverse fluctuations.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {H K : Op N} {a p C h E e A B m r d F : ℝ} {ψ v g : Space N}

def ceilingFactor (C B m : ℝ) : ℝ := 1 + (36*C*B/m^2)^2

def comparisonCost (C A m : ℝ) : ℝ := (1/(2*m)+1)^2/m^2 * (3*C*(Real.sqrt A+1))

variable (hc : FormControl H K a C p)
include hc

theorem FormControl.ceiling (gs : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hm : 0 < m) (hB : 0 < B)
    (hp : 1 ≤ N*p) (hx : m*N ≤ expval (jx N) ψ) (hw : squeezeWitness ψ (B*p))
    (hs : 3*B*p ≤ m^2) :
    h ≤ ceilingFactor C B m * a*N*p^2 := by
  have ha := hc.positive
  have hC := zero_lt_one.trans_le hc.factor
  have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hp) hn.le
  rcases le_total h (a*N*p^2) with ht|ht
  · unfold ceilingFactor
    linarith only [ht,show 0 ≤ (36*C*B/m^2)^2*a*N*p^2 by positivity]
  let z := Real.sqrt (a*h*N)
  have hz : a*(N*p) ≤ z := by
    apply Real.le_sqrt_of_sq_le
    linarith only [mul_le_mul_of_nonneg_left ht (mul_pos ha hn).le]
  have ht' := (hc.moments hp hh gs).2
  have hl := cost_floor hn hm gs.unit hx hw
  have h₀ : m^2*h ≤ 36*C*B*p*z := by
    apply (mul_le_mul_iff_of_pos_left hn).mp
    unfold z at *
    linarith only [mul_le_mul_of_nonneg_left hl hh.le,
      mul_le_mul_of_nonneg_left ht' (mul_pos hB hp').le,
      mul_le_mul_of_nonneg_left hs (mul_pos hh hn).le,
      mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ C*B*p*N)]
  have h₁ : h ≤ (36*C*B/m^2)^2 * a*N*p^2 := by
    have h₂ := pow_le_pow_left₀ (by positivity) h₀ 2
    rw [mul_pow (36*C*B*p), show z^2 = a*h*N from Real.sq_sqrt (by positivity)] at h₂
    field_simp
    apply (mul_le_mul_iff_of_pos_right hh).mp
    linarith only [h₂]
  unfold ceilingFactor
  linarith only [h₁,show 0 ≤ a*N*p^2 by positivity]

theorem FormControl.certificate (g₀ : Ground K E g) (gs : Ground (field H (jx N) h) e ψ)
    (hn : 0 < (N:ℝ)) (hh : 0 < h) (hm : 0 < m) (hB : 0 < B)
    (hp : 1 ≤ N*p) (hx : m*N ≤ expval (jx N) ψ) (hw : squeezeWitness ψ (B*p))
    (hs : 3*B*p ≤ m^2) :
    expval K ψ - E ≤ (3*C + ceilingFactor C B m)*(a*(N*p)^2) ∧
      m^2*(N:ℝ)^2 ≤ expval (casimir N) ψ := by
  have ha := hc.positive
  have hC := zero_lt_one.trans_le hc.factor
  obtain ⟨t,w,gw,hz,hq⟩ := central_trial hc.invariant g₀
  have hce := central_energy hz gw.unit hq
  have h₁ := gs.minimum w
  have h₂ := gs.mean
  rw [gw.unit, one_pow, mul_one, field_form] at h₁
  rw [field_form] at h₂
  have hu := hc.upper w gw.unit
  rw [gw.mean] at hu
  have hlim := hc.ceiling gs hn hh hm hB hp hx hw hs
  have hM : expval (jx N) ψ - expval (jx N) w ≤ N := by
    linarith only [(abs_le.mp (mean_magnitude ψ gs.unit)).2,(abs_le.mp (mean_magnitude w gw.unit)).1]
  have hp' : N*p ≤ (N*p)^2 := by nlinarith
  constructor
  · linarith only [h₁,h₂,hu,hc.lower ψ gs.unit,mul_nonneg ha.le (sq_nonneg ‖jz N ψ‖),
      mul_le_mul_of_nonneg_left hM hh.le,mul_le_mul_of_nonneg_right hlim hn.le,
      mul_le_mul_of_nonneg_left hce (mul_pos hC ha).le,
      mul_le_mul_of_nonneg_left hp' (mul_pos hC ha).le,
      mul_le_mul_of_nonneg_left hp (mul_pos hC ha).le,(mul_pos hC ha).le]
  · rw [casimir_form, ←mul_pow]
    have h := pow_le_pow_left₀ (mul_pos hm hn).le (hx.trans
      ((le_abs_self _).trans (mean_le_norm _ gs.unit))) 2
    linarith only [h,sq_nonneg ‖transverse N 1 0 ψ‖,sq_nonneg ‖jz N ψ‖]

theorem FormControl.target (g₀ : Ground K E g)
    (gs : Ground (field H (jx N) (targetField N a A p)) e ψ)
    (hn : 0 < (N:ℝ)) (hp : 1 ≤ N*p) (hA : 0 < A) (hm : 0 < m)
    (hv : ‖v‖ = 1) (he : expval H v - E ≤ F*(a*(N*p)^2))
    (hx : m*N ≤ expval (jx N) v) (hs : 2*(F+C) ≤ A*m) :
    m/2*N ≤ expval (jx N) ψ ∧ squeezeWitness ψ (comparisonCost C A (m/2)*p) := by
  have ha := hc.positive
  have hC := zero_lt_one.trans_le hc.factor
  have ht := gs.minimum v
  have hg := gs.mean
  have hl := g₀.minimum ψ
  rw [hv, one_pow, mul_one, field_form] at ht
  rw [field_form] at hg
  rw [gs.unit, one_pow, mul_one] at hl
  let u := a*(N*p)^2
  have hn' := zero_lt_one.trans_le hp
  have hu : 0 < u := by unfold u; positivity
  have hcost : E - C*u ≤ expval H ψ := by
    have hp' : N*p ≤ (N*p)^2 := by nlinarith
    unfold u
    linarith only [hl,hc.lower ψ gs.unit,mul_nonneg ha.le (sq_nonneg ‖jz N ψ‖),
      mul_le_mul_of_nonneg_left hp' (mul_pos hC ha).le]
  have heq : targetField N a A p * N = A*u := by
    unfold targetField u
    rw [div_mul_cancel₀ _ hn.ne']
    ring
  have h₁ : m/2*N ≤ expval (jx N) ψ := by
    have hh := target_positive hn ha hA hp
    change expval H v - E ≤ F*u at he
    apply (mul_le_mul_iff_of_pos_left hh).mp
    linarith only [ht,hg,hcost,he,mul_le_mul_of_nonneg_left hx hh.le,
      mul_le_mul_of_nonneg_right hs hu.le,congrArg (fun x => m*x) heq]
  let R := 3*C*(Real.sqrt A+1)*(N*p)
  have hR : 0 ≤ R := by unfold R; positivity
  have hV := Real.le_sqrt_of_sq_le (hc.axial hn hp hA gs)
  have h₂ : tiltCost (m/2) (Real.sqrt R) / N = comparisonCost C A (m/2)*p := by
    unfold tiltCost comparisonCost
    rw [show Real.sqrt R/(2*(m/2))+Real.sqrt R = (1/(2*(m/2))+1)*Real.sqrt R by ring,
      mul_pow,Real.sq_sqrt hR]
    unfold R
    field_simp
  rw [←h₂]
  exact ⟨h₁,tilted_witness hn (by positivity) gs.unit h₁ hV⟩

theorem FormControl.selection (g₀ : Ground K E g)
    (gs : Ground (field H (jx N) (targetField N a A p)) e ψ)
    (hn : 0 < (N:ℝ)) (hp : 1 ≤ N*p) (hr : 0 < r) (hd : 0 < d)
    (hs : 2*F ≤ d*r) (hA : 0 < A) (hstrong : 2*(C*(d+4)+C) ≤ A*Real.sqrt (r/8))
    (hN : 1 ≤ r*(N:ℝ)^2) (hu : ‖v‖ = 1)
    (he : expval K v - E ≤ F*(a*(N*p)^2)) (ho : r*(N:ℝ)^2 ≤ expval (casimir N) v) :
    let m := Real.sqrt (r/8)/2
    m*N ≤ expval (jx N) ψ ∧ squeezeWitness ψ (comparisonCost C A m*p) := by
  have ha := hc.positive
  have hC := hc.factor
  have hC' := zero_lt_one.trans_le hC
  have hn' := zero_lt_one.trans_le hp
  obtain ⟨w,hw,ht,hx⟩ := rotational_trial hc.invariant g₀
    (show 0 < a*(N*p)^2 by positivity) hr hd hs hN hu he ho
  have hK := g₀.minimum w
  rw [hw,one_pow,mul_one] at hK
  rw [system_energy] at ht
  have hp' : N*p ≤ (N*p)^2 := by nlinarith
  have hcost : expval H w - E ≤ C*(d+4)*(a*(N*p)^2) := by
    linarith only [hc.upper w hw,mul_le_mul_of_nonneg_left ht hC'.le,
      mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hK),
      mul_le_mul_of_nonneg_left hp' (mul_pos hC' ha).le,
      mul_le_mul_of_nonneg_left (hp.trans hp')
        (by positivity : 0 ≤ C*a*‖jz N w‖^2)]
  exact hc.target g₀ gs hn hp hA (by positivity) hw hcost hx hstrong

end Squeezing.FieldGround
