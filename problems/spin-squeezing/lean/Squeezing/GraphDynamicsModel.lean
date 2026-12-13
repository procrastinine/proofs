module

public import Squeezing.GraphDynamicsDeficit
public import Squeezing.GraphCostProtocol

@[expose] public section

/-!
# A class of nonuniform spin Hamiltonians
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


open GraphEnergy QuarticThermal CollectiveTraces Conjecture

/-- The graph parameters are fixed as the number of sites varies. -/
structure Parameters where
  J : ℝ
  δ : ℝ
  B : ℝ
  κ : ℝ
  M : ℝ
  gap : 2*κ < δ
  upper : δ < J
  bound : 0 < B
  negative : 0 ≤ κ
  positive : 0 ≤ M

namespace Parameters

variable (p : Parameters)

def radius := (p.δ-2*p.κ)/(2*p.δ)
def slope := (p.δ-2*p.κ)/4
def slack := p.slope + penalty (p.J-p.δ)/2
def torqueScale := p.B + penalty p.B
def formScale := p.M + p.κ + p.J + p.torqueScale
def coefficient := speed p.formScale p.torqueScale p.slope p.slack

theorem gap_pos : 0 < p.δ := lt_of_le_of_lt (by linarith only [p.negative]) p.gap
theorem J_pos : 0 < p.J := p.gap_pos.trans p.upper
theorem cap_pos : 0 < p.J-p.δ := sub_pos.mpr p.upper
theorem radius_pos : 0 < p.radius :=
  div_pos (sub_pos.mpr p.gap) (mul_pos (by norm_num) p.gap_pos)
theorem slope_pos : 0 < p.slope := div_pos (sub_pos.mpr p.gap) (by norm_num)
theorem slope_eq : (p.δ/2)*(1-p.radius)-p.κ = p.slope := by
  have hd := p.gap_pos
  unfold radius slope
  field_simp
  ring
theorem slack_pos : 0 < p.slack :=
  add_pos p.slope_pos (div_pos (penalty_pos _) (by norm_num))
theorem torque_pos : 0 < p.torqueScale := add_pos p.bound (penalty_pos _)
theorem form_pos : 0 < p.formScale :=
  add_pos (add_pos_of_nonneg_of_pos (add_nonneg p.positive p.negative) p.J_pos) p.torque_pos
theorem coefficient_pos : 0 < p.coefficient := by
  have h₁ := p.form_pos
  have h₂ := p.torque_pos
  have h₃ := p.slope_pos
  have h₄ := p.slack_pos
  unfold coefficient speed prefactor
  positivity

end Parameters

variable {p : Parameters} {K : Op N} {x z : Mat N}

structure ExchangeBounds (p : Parameters) (K : Op N) : Prop where
  rotation : Rotational K
  lower : ∀ v, -p.κ * expval (loss N) v ≤ expval K v
  upper : ∀ v, expval K v ≤ p.M * expval (loss N) v

structure Admissible (p : Parameters) (K : Op N) (x z : Mat N) : Prop where
  size : 0 < N
  exchange : ExchangeBounds p K
  xy : Upper x (p.J-p.δ)
  axial : Upper z (p.J-p.δ)
  xyNorm : Bounded x p.B
  axialNorm : Bounded z p.B

theorem zero_exchange (p : Parameters) (N : ℕ) : ExchangeBounds p (0:Op N) := by
  refine ⟨⟨?_,Commute.zero_left _,Commute.zero_left _,Commute.zero_left _⟩,?_,?_⟩
  · intro v w
    change ⟪(0:Op N) v,w⟫_ℂ = ⟪v,(0:Op N) w⟫_ℂ
    simp
  · intro v
    simpa only [expval,zero_apply,inner_zero_right,Complex.zero_re,neg_mul,neg_nonpos]
      using mul_nonneg p.negative (form_loss_nonneg v)
  intro v
  simpa only [expval,zero_apply,inner_zero_right,Complex.zero_re]
    using mul_nonneg p.positive (form_loss_nonneg v)

theorem exchange_network {Edge : Type*} [Fintype Edge] {u v : Edge → Fin N} {j : Edge → ℝ}
    (ha : ∀ i, degree u v (fun e => max (-j e) 0) i ≤ p.κ)
    (hb : ∀ i, degree u v (fun e => max (j e) 0) i ≤ p.M) :
    ExchangeBounds p (network u v j) := by
  refine ⟨network_rotational _ _ _,fun w => ?_,fun w => ?_⟩
  · rw [loss,form_weight]
    exact (network_bounds ha hb w).1
  rw [loss,form_weight]
  exact (network_bounds ha hb w).2

/-- This choice of additive constant gives zero exchange energy on
the maximum-spin subspace when both residual matrices vanish. -/
def generator (K : Op N) (J : ℝ) (x z : Mat N) : Op N :=
  K + ((J/2:ℝ):ℂ) • deficit N - ((1/2:ℝ):ℂ) • V x x z

def model (K : Op N) (J a : ℝ) (x z : Mat N) : Op N :=
  generator K J x z + GraphCost.ideal N a

theorem generator_form (K : Op N) (J : ℝ) (x z : Mat N) (v : Space N) :
    expval (generator K J x z) v = expval K v + J/2 * expval (deficit N) v -
      1/2 * expval (V x x z) v := by
  rw [generator,eval_sub,form_add,expval_rsmul,expval_rsmul]

theorem generator_symm (h : Rotational K) (J : ℝ) (x z : Mat N) :
    (generator K J x z).toLinearMap.IsSymmetric := by
  have hs := (h.add ((deficit_rotational N).scalar (J/2))).symmetric
  intro v w
  change ⟪generator K J x z v,w⟫_ℂ = ⟪v,generator K J x z w⟫_ℂ
  rw [generator,sub_apply,sub_apply,inner_sub_left,inner_sub_right,hs.apply_clm,
    smul_apply,smul_apply,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    (V_symmetric x x z).apply_clm]

theorem generator_band (h : Rotational K) (J : ℝ) (x z : Mat N) :
    Band 2 (generator K J x z) :=
  ((Band.invariant (rotational_commute
    (h.add ((deficit_rotational N).scalar (J/2))))).mono (by decide : 0 ≤ 2)).sub
      ((V_band x x z).scalar _)

theorem generator_charge (h : Rotational K) (J : ℝ) (x z : Mat N) :
    Commute (generator K J x z) (jz N) :=
  (h.add ((deficit_rotational N).scalar (J/2))).z.sub_left
    (HybridQuench.commute_scalar (V_charge x z) _)

theorem model_charge (h : Rotational K) (J a : ℝ) (x z : Mat N) :
    Commute (model K J a x z) (jz N) :=
  (generator_charge h J x z).add_left (GraphCost.ideal_charge N a)

theorem model_symm (h : Rotational K) (J a : ℝ) (x z : Mat N) :
    (model K J a x z).toLinearMap.IsSymmetric := by
  intro v w
  change ⟪model K J a x z v,w⟫_ℂ = ⟪v,model K J a x z w⟫_ℂ
  rw [model,add_apply,add_apply,inner_add_left,inner_add_right,
    (generator_symm h J x z).apply_clm,(GraphCost.ideal_symmetric N a).apply_clm]

end Squeezing.GraphDynamics
