module

public import Squeezing.FieldGroundScale

@[expose] public section

/-!
# Which low-energy window is relevant at a prescribed squeezing level?

For target p above the Heisenberg limit, the relevant energy scale of K
is a(Np)². A field of order a N p² is enough to select a polarized
state from this window, and every field that squeezes to order p must
be at most this large up to a constant.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators HybridCasimir Conjecture ChargeTorque
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N} {E e h a p q A B C m d r : ℝ} {ψ v g : Space N}

theorem loosen (hw : squeezeWitness ψ p) (hp : p ≤ q) : squeezeWitness ψ q := by
  obtain ⟨hm,u,v,w,ha,hz,h⟩ := hw
  exact ⟨hm,u,v,w,ha,hz,h.trans (mul_le_mul_of_nonneg_right hp hm.le)⟩

/-- A field that achieves a sufficiently small threshold must obey
this upper bound, even when the contrast is allowed to vanish. -/
theorem field_ceiling (hk : Rotational K) (gs : Ground (field (system K a) (jx N) h) e ψ)
    (ha : 0 ≤ a) (hh : 0 < h) (hn : 0 < (N:ℝ)) (hw : squeezeWitness ψ q)
    (hq : (72*q)^2 ≤ 1/2) : h ≤ 2*72^2*a*N*q^2 := by
  have ht := (crossover_floor hk gs ha hh hn hw).2
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ratio_pos N ha hh).le ht 2)
    (by positivity : 0 ≤ h+a*N)
  rw [ratio_sq N ha hh] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left hq hh.le]

theorem window_certificate (hk : Rotational K) (g₀ : Ground K E g)
    (gs : Ground (field (system K a) (jx N) h) e ψ)
    (ha : 0 < a) (hh : 0 < h) (hn : 0 < (N:ℝ)) (hm : 0 < m)
    (hp : 1 ≤ N*p) (hx : m*N ≤ expval (jx N) ψ) (hw : squeezeWitness ψ (B*p))
    (hq : (72*(B*p))^2 ≤ 1/2) :
    expval K ψ - E ≤ (1/4+2*(72*B)^2)*(a*(N*p)^2) ∧
      m^2*(N:ℝ)^2 ≤ expval (casimir N) ψ := by
  have ht := field_ceiling hk gs ha.le hh hn hw hq
  let A := h*N/a
  have hA : 0 < A := by unfold A; positivity
  have he : A*a/N = h := by unfold A; field_simp
  have gf : Ground (scaledField (system K a) a A) e ψ := by rwa [scaledField, he]
  obtain ⟨h₁,h₂⟩ := scaled_order hk g₀ gf hn ha hA hm hx
  refine ⟨h₁.trans ?_, h₂⟩
  have h₃ : A*a = h*N := div_mul_cancel₀ _ ha.ne'
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hp 2) ha.le
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right ht hn.le]

def targetField (N : ℕ) (a A p : ℝ) : ℝ := (A*(N*p)^2)*a/N

def targetConstant (A m : ℝ) : ℝ :=
  (1/(2*m)+1)^2/m^2 * (Real.sqrt A/2+3/4)

theorem target_positive (hn : 0 < (N:ℝ)) (ha : 0 < a) (hA : 0 < A)
    (hp : 1 ≤ N*p) : 0 < targetField N a A p := by
  have h : 0 < N*p := zero_lt_one.trans_le hp
  unfold targetField
  positivity

theorem target_ratio (hn : 0 < (N:ℝ)) (ha : 0 < a) (hA : 0 < A)
    (hp : 1 ≤ N*p) : ratio N a (targetField N a A p) ≤ Real.sqrt A*p := by
  have hh := target_positive hn ha hA hp
  have hp' : 0 < p := pos_of_mul_pos_right (zero_lt_one.trans_le hp) hn.le
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, Real.sq_sqrt hA.le]
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < targetField N a A p + a*N)).mp
  rw [ratio_sq N ha.le hh]
  have he : targetField N a A p = a*N*(A*p^2) := by unfold targetField; field_simp
  linarith only [he, mul_nonneg hh.le (by positivity : 0 ≤ A*p^2)]

theorem target_cost (hn : 0 < (N:ℝ)) (ha : 0 < a) (hA : 0 < A) (hm : 0 < m)
    (hp : 1 ≤ N*p) :
    crossoverCost N a (targetField N a A p) m ≤ targetConstant A m*p := by
  unfold crossoverCost targetConstant
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h : 3/(4*(N:ℝ)) ≤ 3/4*p := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hp]
  linarith only [h,target_ratio hn ha hA hp]

/-- Only macroscopic total spin is required of the trial state. It
may have a large charge or a vanishing mean. -/
theorem window_selection (hk : Rotational K) (g₀ : Ground K E g)
    (gs : Ground (field (system K a) (jx N) (targetField N a A p)) e ψ)
    (ha : 0 < a) (hn : 0 < (N:ℝ)) (hp : 1 ≤ N*p)
    (hr : 0 < r) (hd : 0 < d) (hs : 2*C ≤ d*r) (hA : 0 < A)
    (hstrong : 2*(d+3) ≤ A*Real.sqrt (r/8))
    (hN : 1 ≤ r*(N:ℝ)^2) (hu : ‖v‖ = 1) (he : expval K v - E ≤ C*(a*(N*p)^2))
    (ho : r*(N:ℝ)^2 ≤ expval (casimir N) v) :
    let m := Real.sqrt (r/8)/2
    m*N ≤ expval (jx N) ψ ∧ squeezeWitness ψ (targetConstant A m*p) := by
  let U := ((N:ℝ)*p)^2
  have hU : 1 ≤ U := by simpa only [one_pow] using! pow_le_pow_left₀ zero_le_one hp 2
  have hU' := zero_lt_one.trans_le hU
  have hm : 0 < Real.sqrt (r/8) := by positivity
  obtain ⟨w,hw,ht,hx⟩ := rotational_trial hk g₀ (mul_pos ha hU') hr hd hs hN hu he ho
  have hcost : expval (system K a) w - E ≤ ((d+3)*U)*a := by
    rw [system_energy] at ht ⊢
    linarith only [ht, mul_le_mul_of_nonneg_right hU (mul_nonneg ha.le (sq_nonneg ‖jz N w‖))]
  have hA' : 2*((d+3)*U) ≤ A*U*Real.sqrt (r/8) := by
    linarith only [mul_le_mul_of_nonneg_right hstrong hU'.le]
  have hM := (scaled_selection (A:=A*U) g₀ gs hn ha (mul_pos hA hU') hm hw hcost hx hA').1
  have hp' : 0 < Real.sqrt (r/8)/2 := by positivity
  have hh := target_positive hn ha hA hp
  exact ⟨hM,loosen (crossover_upper hk gs ha.le hh hn hp' hM) (target_cost hn ha hA hp' hp)⟩

end Squeezing.FieldGround
