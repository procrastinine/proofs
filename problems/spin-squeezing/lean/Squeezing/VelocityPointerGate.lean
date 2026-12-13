module

public import Squeezing.VelocityPointerCharge

@[expose] public section

/-!
# A contraction that clips the charge

Multiplication by a function of the charge does not change energy.
We use a contraction P such that qP is the clipped charge. Its complement
is small in thermal norm and is uniformly bounded as a multiplier.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

variable {N : ℕ} {m : Magnet N} {ε β k : ℝ} {A H : Op N}

def ratio (k x : ℝ) := if x = 0 then 1 else clip k x / x

theorem ratio_one (h : |ε| ≤ k) : ratio k ε = 1 := by
  rw [ratio,clip_id h]
  split
  next => rfl
  next he => exact div_self he

theorem ratio_le (hk : 0 ≤ k) (x : ℝ) : |ratio k x| ≤ 1 := by
  rw [ratio]
  split
  next => simp
  next h =>
    rw [abs_div,div_le_iff₀ (abs_pos.mpr h),one_mul]
    exact clip_le _ _ hk

theorem ratio_clips (hk : 0 ≤ k) (x : ℝ) : x * ratio k x = clip k x := by
  rw [ratio]
  split
  next h =>
    subst x
    rw [zero_mul,clip_id (by rwa [abs_zero])]
  next h => exact mul_div_cancel₀ _ h

theorem ratio_error (hk : 1 ≤ k) (x : ℝ) : |1-ratio k x| ≤ |x-clip k x| := by
  rcases le_total |x| k with h|h
  · rw [ratio_one h,sub_self,abs_zero]
    exact abs_nonneg _
  rw [←ratio_clips (zero_le_one.trans hk),show x-x*ratio k x = x*(1-ratio k x) by ring,
    abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (hk.trans h)

def gate (b : m.Frame) (ε k : ℝ) :=
  spectral b.B (fun i => ratio k (ε*b.charge i))

theorem gate_level (b : m.Frame) (ε k : ℝ) (i : b.ι) :
    gate b ε k (b.B i) = (ratio k (ε*b.charge i):ℂ) • b.B i := spectral_level _ _ _

theorem gate_norm (b : m.Frame) (ε : ℝ) (hk : 0 ≤ k) : ‖gate b ε k‖ ≤ 1 :=
  spectral_norm _ zero_le_one (fun _ => ratio_le hk _)

theorem gate_fixed (b : m.Frame) (ε k : ℝ) : Commute m.Q (gate b ε k) :=
  spectral_fixed b.hq (gate_level _ _ _)

theorem gate_energy (b : m.Frame) (ε k : ℝ) : Commute m.H (gate b ε k) :=
  spectral_fixed b.hE (gate_level _ _ _)

theorem gate_clips (b : m.Frame) (ε : ℝ) (hk : 0 ≤ k) :
    axial m.Q ε*gate b ε k = capped b ε k := by
  apply on_basis b.B
  intro i
  rw [mul_apply_eq_comp,gate_level,map_smul,axial_level,capped_level,smul_smul,mul_comm,
    ←Complex.ofReal_mul,ratio_clips hk]

theorem regular_commute (h : Commute H A) : regular H A = ‖A‖ := by
  rw [regular,comm_eq,h.eq,sub_self,norm_zero,add_zero]

theorem work_commute (h : H.toLinearMap.IsSymmetric) (hc : Commute H A) (β : ℝ) :
    work H A β ≤ ‖A‖ := by
  rw [work,comm_eq,hc.eq,sub_self]
  exact add_le_of_nonpos_right ((thermal_le_norm h).trans_eq norm_zero)

theorem gate_small (b : m.Frame) (ε β : ℝ) (hk : 1 ≤ k) :
    thermal m.H (1-gate b ε k) β ≤ thermal m.H (remnant b ε k) β := by
  have := b.inhabited
  apply (sq_le_sq₀ thermal_nonneg thermal_nonneg).mp
  rw [thermal_basis b.hE,thermal_basis b.hE]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
    (QuarticThermal.Distance.law_pos _ _ _).le
  have he : (1-gate b ε k) (b.B i) = (↑(1-ratio k (ε*b.charge i)):ℂ) • b.B i := by
    rw [sub_apply,one_apply_eq_self,gate_level,Complex.ofReal_sub,Complex.ofReal_one,
      sub_smul,one_smul]
  rw [he,remnant_level,norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (ratio_error hk _) (norm_nonneg _)) 2

theorem gate_contract (b : m.Frame) (ε β : ℝ) (hk : 0 ≤ k) (T : Op N) :
    thermal m.H (T*gate b ε k) β ≤ thermal m.H T β := by
  have := b.inhabited
  apply (sq_le_sq₀ thermal_nonneg thermal_nonneg).mp
  rw [thermal_basis b.hE,thermal_basis b.hE]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_
    (QuarticThermal.Distance.law_pos _ _ _).le
  rw [mul_apply_eq_comp,gate_level,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (ratio_le hk _)) 2

theorem gate_rest_norm (b : m.Frame) (ε : ℝ) (hk : 0 ≤ k) : ‖1-gate b ε k‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add norm_one.le (gate_norm b ε hk)).trans_eq (by norm_num))

theorem gate_rest (b : m.Frame) (ε k : ℝ) : Commute m.H (1-gate b ε k) :=
  (Commute.one_right _).sub_right (gate_energy b ε k)

theorem gate_rest_charge (b : m.Frame) (ε k : ℝ) : Charged m.Q (1-gate b ε k) 0 :=
  Charged.zero.mpr ((Commute.one_right _).sub_right (gate_fixed b ε k))

theorem capped_charge (b : m.Frame) (ε k : ℝ) : Charged m.Q (capped b ε k) 0 :=
  Charged.zero.mpr (spectral_fixed b.hq (capped_level _ _ _))

theorem gated_multiplier (b : m.Frame) (ε : ℝ) (hk : 0 ≤ k)
    {F : Op N} {C D : ℝ} (hf : Multiplier m.H F β C) (ha : ‖A‖ ≤ D) :
    Multiplier m.H ((F-A*axial m.Q ε)*gate b ε k) β (C*1+D*k) := by
  rw [sub_mul,mul_assoc,gate_clips b ε hk]
  have hm : regular m.H (gate b ε k) ≤ 1 := by
    rw [regular_commute (gate_energy b ε k)]
    exact gate_norm b ε hk
  exact (hf.times m.hH hm).sub
    (.bounded m.hH ((norm_mul_le _ _).trans (mul_le_mul ha (capped_norm b ε hk)
      (norm_nonneg _) ((norm_nonneg _).trans ha)))) m.hH

end Squeezing.Velocity.Pointer
