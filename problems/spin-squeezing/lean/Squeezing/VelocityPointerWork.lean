module

public import Squeezing.VelocityPointerCost
public import Squeezing.VelocityPointerState

@[expose] public section

/-!
# Unconditional workload of the finite pointer protocol

After forgetting both pointer outcomes the circuit uses fewer than
6w pulses in total. At w comparable with square
root volume its cost stays bounded independently of the volume.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N k w : ℕ} {H X Y : Op N} {K C R β : ℝ}

abbrev width (R : ℝ) := ⌊R⌋₊ + 1

theorem width_large (R : ℝ) : R ≤ width R := by
  unfold width
  rw [Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem width_small (hr : 1 ≤ R) : (width R:ℝ) ≤ 2 * R := by
  unfold width
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hr,Nat.floor_le (zero_le_one.trans hr)]

def weight (j : Outcome w) := packet j.2 * packet j.1

theorem weight_unit (w : ℕ) [NeZero w] : ∑ j : Outcome w, weight j^2 = 1 := by
  simp only [Fintype.sum_prod_type,weight,mul_pow,←Finset.sum_mul,packet_unit,one_mul]

def train (p : Meter X) (s : Meter Y) (j : Outcome w) :=
  s.U ^ j.2.val * p.U ^ j.1.val

theorem discard_eq (p : Meter X) (s : Meter Y) (j : Outcome w) :
    discard p s j = (weight j:ℂ) • train p s j := by
  rw [discard,orbit,orbit,scalar_mul,mul_scalar,smul_smul,weight,Complex.ofReal_mul]
  rfl

theorem train_unit (p : Meter X) (s : Meter Y) (j : Outcome w) :
    train p s j ∈ unitary (Op N) := mul_mem (pow_mem s.unit _) (pow_mem p.unit _)

theorem train_word {P : Op N → Prop} (p : Meter X) (s : Meter Y)
    (hx : P X) (hy : P Y) (j : Outcome w) :
    Word (Pulse P) (j.1.val+j.2.val) (train p s j) :=
  Word.pair ⟨X,hx,p,rfl⟩ ⟨Y,hy,s,rfl⟩ _ _

theorem train_length (hr : 1 ≤ R) (j : Outcome (width R)) :
    ((j.1.val+j.2.val:ℕ):ℝ) ≤ 12 * R := by
  have hj : j.1.val+j.2.val ≤ 6*width R := by
    have h₁ := j.1.isLt
    have h₂ := j.2.isLt
    omega
  exact (show ((j.1.val+j.2.val:ℕ):ℝ) ≤ 6 * (width R:ℝ) by exact_mod_cast hj).trans
    (by linarith only [width_small hr])

theorem train_energy (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (p : Meter X) (s : Meter Y) (x : Local k C R X) (y : Local k C R Y)
    (hr : 1 ≤ R) (hβ : 0 < β) (j : Outcome (width R)) :
    thermal H (comm H (train p s j)) β ≤ circuitCost k K C β 12 :=
  circuit_energy h e x (train_word p s x y j) (zero_lt_one.trans_le hr) hβ (train_length hr j)

def workloadBound (k : ℕ) (K C β : ℝ) :=
  Real.sqrt (2 * (1 + circuitCost k K C β 12 ^ 2))

theorem work_bound (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (p : Meter X) (s : Meter Y) (x : Local k C R X) (y : Local k C R Y)
    (hr : 1 ≤ R) (hβ : 0 < β) :
    workload H (discard (w:=width R) p s) β ≤ workloadBound k K C β := by
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  conv_rhs =>
    rw [←one_mul (1+_)]
    lhs; rw [←weight_unit (width R)]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [discard_eq,comm_scalar,thermal_smul h,norm_smul,CStarRing.norm_of_mem_unitary
    (train_unit p s j),mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_add,mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ thermal_nonneg (train_energy h e p s x y hr hβ j) 2) (sq_nonneg _)) _

def lossBound (k : ℕ) (C : ℝ) := 288+4*(12*(2*k*C*C))^2

theorem loss_bound (x : Local k C R X) (y : Local k C R Y) (hr : 1 ≤ R) :
    loss X Y (width R) ≤ lossBound k C / R^2 := by
  have hr' := zero_lt_one.trans_le hr
  have he : 3 * width R * (2*‖comm X Y‖) ≤ 12*(2*k*C*C)/R := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (width_small hr) (by norm_num : (0:ℝ) ≤ 3))
      (mul_le_mul_of_nonneg_left (x.1.small y.1) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity) (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [loss,lossBound,add_div,mul_div_assoc,←div_pow]
  exact add_le_add
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hr')
      (pow_le_pow_left₀ hr'.le (width_large R) 2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (by norm_num))

end Squeezing.Velocity.Pointer
