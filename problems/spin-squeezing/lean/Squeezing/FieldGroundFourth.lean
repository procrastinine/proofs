module

public import Squeezing.FieldGroundEdge

@[expose] public section

/-!
# Fourth moment of a quadratic trial state

A quadratic ground state at scale s has second and fourth moments of
charge bounded by constants times s and s². The fourth moment follows
from the Ward identity applied to the state after one charge insertion.
The energy of a rotational reference Hamiltonian in the same field
bounds the remaining matrix elements independently of which spin sectors
contain the competing ground vectors.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture SpinBath ChargeTorque Axial
open scoped InnerProductSpace

variable {N : ℕ} {K : Op N} {h E E₀ b s : ℝ} {ψ v : Space N}

theorem rotational_zero (N : ℕ) : Rotational (0 : Op N) := by
  refine ⟨?_,Commute.zero_left _,Commute.zero_left _,Commute.zero_left _⟩
  intro v w
  change inner ℂ (0:Space N) w = inner ℂ v (0:Space N)
  simp

theorem zero_form (v : Space N) : expval (0 : Op N) v = 0 := by
  change (inner ℂ v (0:Space N)).re = 0
  simp

theorem zero_aligned (N : ℕ) : Ground (0 : Op N) 0 (plusX N) :=
  ground_of_minimum (rotational_zero _).symmetric (fun w => by rw [zero_form,zero_mul])
    (plusX_norm N) (zero_form _)

theorem empty_field (N : ℕ) (hh : 0 ≤ h) :
    Ground (field 0 (jx N) h) (-h*N/2) (plusX N) := by
  obtain ⟨e,v,g⟩ := base_ground (rotational_zero N) h
  have ht := g.minimum (plusX N)
  rw [plusX_norm,one_pow,mul_one,field_form,zero_form,aligned_mean] at ht
  have he := g.mean
  rw [field_form,zero_form] at he
  have eq : e = -h*N/2 := by
    linarith only [he,ht,mul_le_mul_of_nonneg_left
      (abs_le.mp (mean_magnitude v g.unit)).2 hh]
  rw [←eq]
  apply ground_of_minimum g.symmetric g.minimum (plusX_norm N)
  rw [field_form,zero_form,aligned_mean,eq]
  ring

theorem charge_fourth (hu : ‖ψ‖ = 1) :
    (‖jz N ψ‖^2)^2 ≤ ‖jz N (jz N ψ)‖^2 := by
  have ht := mean_le_norm ((jz N)^2) hu
  rw [z_square N, abs_of_nonneg (sq_nonneg _)] at ht
  exact pow_le_pow_left₀ (sq_nonneg _) ht 2

theorem quadratic_trial (hk : Rotational K) (g₀ : Ground (field K (jx N) h) E₀ v)
    (g : Ground (field (system K b) (jx N) h) E ψ)
    (hb : 0 < b) (hh : 0 < h) (hs : 1 ≤ s) (hscale : h*N ≤ b*s^2) :
    E - E₀ ≤ 3*b*s ∧ ‖jz N ψ‖^2 ≤ 3*s ∧ ‖jz N (jz N ψ)‖^2 ≤ 10*s^2 := by
  have hm := (abs_le.mp (mean_magnitude ψ g.unit)).2
  have he : E - E₀ ≤ 3*b*s := by
    have hr : Real.sqrt (b*h*N) ≤ b*s := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left hscale hb.le]⟩
    linarith only [hr,penalty_cost hk hb.le hh g₀ g,
      mul_le_mul_of_nonneg_left hs hb.le,hb]
  have hf := g.mean
  rw [field_form,system_energy] at hf
  have hl := g₀.minimum ψ
  rw [g.unit,one_pow,mul_one,field_form] at hl
  have hv : ‖jz N ψ‖^2 ≤ 3*s := by
    apply (mul_le_mul_iff_of_pos_left hb).mp
    linarith only [hf,he,hl]
  refine ⟨he,hv,?_⟩
  have hw := charge_energy (ChargeTorque.charge hk b) g
  rw [above_form,field_form,system_energy] at hw
  have ht := g₀.minimum (jz N ψ)
  rw [field_form] at ht
  have hs' : 0 ≤ s := by linarith
  apply (mul_le_mul_iff_of_pos_left hb).mp
  linarith only [hw,ht,hscale,mul_le_mul_of_nonneg_left hm hh.le,
    mul_le_mul_of_nonneg_right he (sq_nonneg ‖jz N ψ‖),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ b*s by positivity),
    (by positivity : 0 ≤ b*s^2)]

/-- A moving potential can have competing quadratic and quartic scales. -/
def polynomial (a c m : ℝ) : ℝ := a*m^2+c*m^4

theorem polynomial_form (a c : ℝ) (v : Space N) :
    expval (profile N (polynomial a c)) v =
      a*‖jz N v‖^2 + c*‖jz N (jz N v)‖^2 := by
  rw [QuarticThermal.profile_form,EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq (jz N (jz N v)),Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change polynomial a c _ * ‖v x‖^2 =
    a*‖(∑ i,z x i)*v x‖^2+c*‖(∑ i,z x i)*((∑ i,z x i)*v x)‖^2
  rw [ChainPhase.z_sum,←Complex.ofReal_ofNat,←Complex.ofReal_div,norm_mul,norm_mul,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow,mul_pow,sq_abs]
  unfold polynomial
  ring

end Squeezing.FieldGround
