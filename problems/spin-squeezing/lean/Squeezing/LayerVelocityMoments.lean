module

public import Squeezing.LayerFrame

@[expose] public section

/-!
# Uniform moment bounds for charges and angular velocity

Positive definiteness controls the squared rescaled charge and the
squared force by the added energy. The square of this energy has
bounded Gibbs expectation, uniformly in the exchange coupling. We
use the same estimate for forward and reverse transitions.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter
open scoped Topology

variable {n : ℕ} {κ α J m r c C : ℝ}

theorem step_le (hn : 0 < n) : step n ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [step_sq,one_pow,div_le_iff₀ (volume_pos hn),one_mul]
  exact volume_one hn

theorem polynomial {x v s : ℝ} (_hv : 0 ≤ v) (_hs : 0 ≤ s) (hx : x^2 ≤ s*(1+v))
    (k : ℕ) (hk : k ≤ 4) : |x|^k ≤ (1+2*s^2)*(1+v^2) := by
  have h₁ : |x|^k ≤ 1+(x^2)^2 := by
    rcases le_total |x| 1 with h|h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (sq_nonneg _))
    have he : |x|^4 = (x^2)^2 := by rw [←sq_abs x,←pow_mul]
    exact (pow_le_pow_right₀ h hk).trans (he.le.trans (le_add_of_nonneg_left zero_le_one))
  apply h₁.trans
  have h₂ := pow_le_pow_left₀ (sq_nonneg x) hx 2
  linear_combination h₂ + s^2*sq_nonneg (v-1) + sq_nonneg v

namespace Form

variable (F : Form)

def V (i : Joint n) := F.value (q i.1) (Dimer.ell i.2)

def force (i : Joint n) := F.dq (q i.1) (Dimer.ell i.2)

def avg (n : ℕ) (J κ α : ℝ) (f : Joint n → ℝ) :=
  ∑ i, F.probability n J κ α i * f i

def budget (c C : ℝ) :=
  1 + (4/c)^2 * F.multiplier (F.rate c) C

def cap (c C s : ℝ) := (1+2*s^2)*F.budget c C

def speed (C r : ℝ) := (C/r)^2 * (4*F.a + F.a^2)

theorem budget_pos (hc : 0 < c) (hC : 0 < C) : 0 < F.budget c C := by
  have := F.multiplier_pos (F.rate_pos hc) hC
  unfold budget
  positivity

theorem cap_pos (hc : 0 < c) (hC : 0 < C) (s : ℝ) : 0 < F.cap c C s := by
  have := F.budget_pos hc hC
  unfold cap
  positivity

theorem speed_nonneg (C r : ℝ) : 0 ≤ F.speed C r := by
  have := F.ha
  unfold speed
  positivity

theorem V_nonneg (i : Joint n) : 0 ≤ F.V i := F.nonneg _ _

theorem force_bound (i : Joint n) : F.force i^2 ≤ 2*F.a*F.V i := F.dq_sq _ _

theorem coordinate_bound (i : Joint n) : q i.1 ^ 2 ≤ (1/F.lower)*(1+F.V i) := by
  have h := F.lower_pos
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  change _ ≤ 1*(1 + F.value _ _)
  linarith only [F.lower_bound (q i.1) (Dimer.ell i.2)]

theorem power_kernel (hc : 0 < c) (hl : c ≤ α) (q l : ℝ) :
    F.kernel α q l * (1+F.value q l^2) ≤
      F.kernel α q l + (4/c)^2*Thermal.gaussian (F.rate c) q := by
  have hv := F.nonneg q l
  have ht : F.value q l ≤ (4/c)*Real.exp (c*F.value q l/4) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    field_simp
    linarith
  rw [mul_add,mul_one]
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv ht 2) (F.pos _ _ _).le).trans
  rw [mul_pow,mul_left_comm,kernel,Thermal.gaussian,pow_two (Real.exp _),
    ←Real.exp_add,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp,rate]
  linear_combination F.value q l*hl + (c/2)*F.lower_bound q l

theorem budget_bound (hn : 0 < n) (J κ : ℝ) (hc : 0 < c)
    (hl : c ≤ α) (hu : α ≤ C) :
    F.avg n J κ α (fun i => 1 + F.V i^2) ≤ F.budget c C := by
  have h (i : Index n) :
      Dimer.E (n:=n) κ α (fun x => F.kernel α (q i) (Dimer.ell x) *
        (1+F.value (q i) (Dimer.ell x)^2)) ≤
      F.w n κ α (q i) + (4/c)^2*Thermal.gaussian (F.rate c) (q i) := by
    apply le_trans (Dimer.E_mono κ α (fun x => F.power_kernel hc hl _ (Dimer.ell x)))
    rw [Dimer.E_add,Dimer.E_const,w]
  rw [avg,test,div_le_iff₀ (F.denominator_pos _ _ _ _)]
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (exchange_pos (α*J) i).le)).trans
  simp only [mul_add,Finset.sum_add_distrib]
  change F.denominator n (α*J) κ α + mass n (α*J)
    (fun t => (4/c)^2*Thermal.gaussian (F.rate c) t) ≤ _
  rw [mass_scalar,budget,add_mul,one_mul,mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (F.gaussian_mass hn _ _ (hc.trans_le hl) hu (F.rate_pos hc)) (sq_nonneg _)) _

theorem avg_bound (hn : 0 < n) (J κ : ℝ) (hc : 0 < c) (hl : c ≤ α) (hu : α ≤ C)
    {f : Joint n → ℝ} {s : ℝ} (hs : 0 ≤ s) (hf : ∀ i, f i ^ 2 ≤ s*(1+F.V i))
    (k : ℕ) (hk : k ≤ 4) : F.avg n J κ α (fun i => |f i|^k) ≤ F.cap c C s := by
  have ht := F.budget_bound hn J κ hc hl hu
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1+2*s^2))
  rw [avg,avg,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (1+2*s^2)]
  exact mul_le_mul_of_nonneg_left (polynomial (F.V_nonneg i) hs (hf i) k hk)
    (F.probability_pos _ _ _ _ _).le

theorem charge_bound (hn : 0 < n) (J κ : ℝ) (hc : 0 < c) (hl : c ≤ α) (hu : α ≤ C)
    (k : ℕ) (hk : k ≤ 4) :
    F.avg n J κ α (fun i => |q i.1|^k) ≤ F.cap c C (1/F.lower) :=
  F.avg_bound hn J κ hc hl hu (one_div_pos.mpr F.lower_pos).le F.coordinate_bound k hk

theorem speed_bound (hn : 0 < n) (ha : 0 < α) (hu : α ≤ C) (hr : 0 < r)
    (i : Joint n) :
    F.forward α r i^2 ≤ F.speed C r*(1+F.V i) ∧
    F.reverse α r i^2 ≤ F.speed C r*(1+F.V i) := by
  have ht := pow_le_pow_left₀ (div_pos ha hr).le (div_le_div_of_nonneg_right hu hr.le) 2
  have hv := F.V_nonneg i
  have he := pow_le_one₀ (step_pos hn).le (step_le hn) (n:=2)
  have hf := F.force_bound i
  have h := F.ha
  rw [forward,reverse,mul_pow (α/r),mul_pow (α/r),speed,mul_assoc ((C/r)^2)]
  change (α/r)^2*(F.force i+_)^2 ≤ _ ∧ (α/r)^2*(F.force i-_)^2 ≤ _
  constructor <;> apply (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans <;>
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  · linear_combination 2*hf + sq_nonneg (F.force i - F.a*step n/2) +
      (F.a^2/2)*he + (by positivity : 0 ≤ F.a^2/2) + 4*h.le + F.a^2*hv
  · linear_combination 2*hf + sq_nonneg (F.force i + F.a*step n/2) +
      (F.a^2/2)*he + (by positivity : 0 ≤ F.a^2/2) + 4*h.le + F.a^2*hv

end Form
end Squeezing.Layer.Thermal
