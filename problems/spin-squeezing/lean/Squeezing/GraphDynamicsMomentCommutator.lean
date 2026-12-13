module

public import Squeezing.GraphDynamicsMomentPowers

@[expose] public section

/-!
# A commutator estimate uniform in the moment order
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open Mixed Velocity GraphEnergy
open scoped InnerProductSpace

variable {N L p k l m : ℕ} {R C U a b : ℝ} {A : Op N} {x : Space N}

theorem pair_power (A : Op N) (hu : 0 < U) (hp : 2*((p:ℝ)+1) ≤ U)
    (u v : Space N) (s : ℕ × ℕ) (hs : s ∈ pairs N) :
    |entry A u (((shifted N U)^(p+1)) v) s.1 s.2 -
      entry A (((shifted N U)^(p+1)) u) v s.1 s.2| ≤
      (U * Real.exp 1) * |entry A u (((shifted N U)^p) v) s.1 s.2| := by
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hs
  simp only [entry,shifted_power,P_weight,map_smul,re_smul_left,re_smul]
  rw [←sub_mul,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((s.2:ℝ)+U)^p),←mul_assoc,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (nearby_powers hu hp h₁ h₂) (abs_nonneg _)

theorem Controlled.power_form (h : Controlled A U C) (hp : 2*((p:ℝ)+1) ≤ U)
    (u v : Space N) :
    |(⟪u,A (((shifted N U)^(p+1)) v) - ((shifted N U)^(p+1)) (A v)⟫_ℂ).re| ≤
      10*C*Real.exp 1*U * (‖u‖ * ‖((shifted N U)^(p+1)) v‖) := by
  have hu := zero_lt_one.trans_le h.radius
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    (pair_power A hu hp u v))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,h.entries,h.entries] at hh
  have he : ((shifted N U)^(p+1)).toLinearMap.IsSymmetric := by
    rw [shifted_power]
    exact weight_symm _ _
  rw [he.apply_clm] at hh
  rw [inner_sub_right,Complex.sub_re]
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (h.absolute u (((shifted N U)^p) v)) (by positivity)).trans_eq ?_)
  rw [pow_succ',mul_apply_eq_comp]
  ring

theorem Controlled.power_commutator (h : Controlled A U C) (hp : 2*(p:ℝ) ≤ U) (v : Space N) :
    ‖A (((shifted N U)^p) v) - ((shifted N U)^p) (A v)‖ ≤
      10*C*Real.exp 1*U * ‖((shifted N U)^p) v‖ := by
  have hC := h.scale
  have hu := zero_lt_one.trans_le h.radius
  cases p with
  | zero =>
    rw [pow_zero,one_apply_eq_self,one_apply_eq_self,sub_self,norm_zero]
    positivity
  | succ p =>
    rw [Nat.cast_succ] at hp
    let u := A (((shifted N U)^(p+1)) v) - ((shifted N U)^(p+1)) (A v)
    have hh := h.power_form hp u v
    change |(⟪u,u⟫_ℂ).re| ≤ _ at hh
    rw [Ward.norm_square,abs_of_nonneg (sq_nonneg _)] at hh
    change ‖u‖ ≤ _
    by_cases hz : u=0
    · rw [hz,norm_zero]
      positivity
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    linarith only [hh]

def graphPrice (C a b : ℝ) := (b+a)+10*C+10*C*Real.exp 1

theorem graphPrice_nonneg (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ graphPrice C a b := by unfold graphPrice; positivity

theorem Controlled.power_step (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hU : R ≤ U) (hp : 2*(p:ℝ) ≤ U) (hx : Below L x) :
    a * ‖((shifted N U)^(p+1)) x‖ ≤
      ‖((shifted N U)^p) (A x)‖ + graphPrice C a b * U * ‖((shifted N U)^p) x‖ := by
  have hu := h.radius.trans hU
  have hw := h.enlarge hU
  have hq := hc.enlarge (zero_le_one.trans h.radius) hU ha.le hb
  have h₁ := hw.graph_norm (add_nonneg hb ha.le) hq (hx.shift_power U p)
  have h₂ := hw.power_commutator hp x
  have h₃ := norm_le_norm_sub_add (A (((shifted N U)^p) x)) (((shifted N U)^p) (A x))
  have h₄ := mul_le_mul_of_nonneg_right hu
    (mul_nonneg h.scale (norm_nonneg (((shifted N U)^p) x)))
  rw [pow_succ',mul_apply_eq_comp,graphPrice]
  linarith only [h₁,h₂,h₃,h₄]

end Squeezing.GraphDynamics
