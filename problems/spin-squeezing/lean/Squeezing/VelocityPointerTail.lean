module

public import Squeezing.VelocityPointerTest

@[expose] public section

/-!
# Stability of the axial tails under a change of preparation

Moving between two charge eigenspaces costs the fourth power of the
charge change in the squared norm of a double commutator. This controls
the output second-moment tails without any restriction on the initial
fourth moment.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter
open scoped Topology

variable {N : ℕ} {m : Magnet N} {ε β k : ℝ}

theorem tail_shift (hk : 0 < k) (x y : ℝ) :
    (y-clip k y)^2 ≤ 2*(x-clip (k/2) x)^2 + 8/k^2 * ((y-x)^2)^2 := by
  have hx : |x| ≤ |x-clip (k/2) x| + k/2 := by
    have hh := abs_add_le (x-clip (k/2) x) (clip (k/2) x)
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add_right (abs_clip (by positivity) _) _)
  have hy : |y| ≤ |x| + |y-x| := by
    simpa only [add_sub_cancel] using abs_add_le x (y-x)
  have hz : |y-x| ≤ k/2 + 2/k*(y-x)^2 := by
    field_simp
    nlinarith [sq_nonneg (k-2*|y-x|),sq_abs (y-x),sq_nonneg (y-x)]
  have hl : |y-clip k y| ≤ |x-clip (k/2) x| + 2/k*(y-x)^2 := by
    rcases le_total |y| k with h|h
    · rw [clip_id h,sub_self,abs_zero]; positivity
    rcases le_total y 0 with h₀|h₀
    · rw [abs_of_nonpos h₀] at h hy
      rw [clip,max_eq_left (by linarith : y ≤ -k),min_eq_right (by linarith),
        abs_of_nonpos (by linarith)]
      linarith only [hx,hy,hz]
    rw [abs_of_nonneg h₀] at h hy
    rw [clip,min_eq_left (h.trans (le_max_right ..)),abs_of_nonneg (by linarith)]
    linarith only [hx,hy,hz]
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at h₂
  refine h₂.trans ?_
  have ht := sq_nonneg (|x-clip (k/2) x| - 2/k*(y-x)^2)
  rw [sub_sq,sq_abs,mul_pow (2/k),div_pow] at ht
  rw [add_sq,sq_abs,mul_pow (2/k),div_pow]
  linear_combination ht

def remnant (b : m.Frame) (ε k : ℝ) := axial m.Q ε - capped b ε k

theorem remnant_level (b : m.Frame) (ε k : ℝ) (i : b.ι) :
    remnant b ε k (b.B i) =
      (↑(ε*b.charge i - clip k (ε*b.charge i)):ℂ) • b.B i := by
  rw [remnant,sub_apply,axial_level,capped_level,Complex.ofReal_sub,sub_smul]

theorem spectral_fixed {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)}
    {A B : Op N} {f g : ι → ℂ}
    (ha : ∀ i, A (b i) = f i • b i) (hb : ∀ i, B (b i) = g i • b i) :
    Commute A B := by
  change A*B = B*A
  apply on_basis b
  intro i
  rw [mul_apply_eq_comp,mul_apply_eq_comp,hb,ha,map_smul,map_smul,hb,ha,smul_smul,
    smul_smul,mul_comm]

theorem remnant_fixed (b : m.Frame) (ε k : ℝ) : Commute m.Q (remnant b ε k) :=
  spectral_fixed b.hq (remnant_level _ _ _)

theorem diff_entry (b : m.Frame) (ε : ℝ) (T : Op N) (i j : b.ι) :
    b.entry (comm (axial m.Q ε) T) i j =
      (↑(ε*b.charge j-ε*b.charge i):ℂ)*b.entry T i j := by
  rw [Magnet.Frame.entry,comm_eq,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    inner_sub_right,entry_eval (axial_level b ε),axial_level,map_smul,inner_smul_right,
    Complex.ofReal_sub,sub_mul]
  rfl

theorem tail_entry (b : m.Frame) (ε : ℝ) (hk : 0 < k) (T : Op N) (i j : b.ι) :
    ‖b.entry (remnant b ε k*T) i j‖^2 ≤
      2 * ‖b.entry (T*remnant b ε (k/2)) i j‖^2 +
      8/k^2 * ‖b.entry (comm (axial m.Q ε) (comm (axial m.Q ε) T)) i j‖^2 := by
  rw [diff_entry,diff_entry,←mul_assoc,←sq,←Complex.ofReal_pow]
  simp only [Magnet.Frame.entry,mul_apply_eq_comp,entry_eval (remnant_level b ε k),
    remnant_level,map_smul,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  have h := mul_le_mul_of_nonneg_right (tail_shift hk (ε*b.charge i) (ε*b.charge j))
    (sq_nonneg ‖inner ℂ (b.B j) (T (b.B i))‖)
  simpa only [add_mul,mul_assoc] using h

theorem tail_thermal (b : m.Frame) (ε β : ℝ) (hk : 0 < k) (T : Op N) :
    thermal m.H (remnant b ε k*T) β ^ 2 ≤ 2*thermal m.H (T*remnant b ε (k/2)) β ^ 2 +
      8/k^2 * thermal m.H (comm (axial m.Q ε) (comm (axial m.Q ε) T)) β ^ 2 := by
  simp only [thermal_sq m.hH,b.forward,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_left (tail_entry b ε hk T i j) (b.prob_pos β i).le
  linarith only [h]

theorem tail_prepared {ι : Type*} [Fintype ι] {T : ι → Op N} {σ : Op N}
    (b : m.Frame) (c : Compatible m.H m.Q σ T β) (ε : ℝ) (hk : 0 < k) :
    Ward.prepared σ (remnant b ε k) ^ 2 ≤
      2*(∑ i, ‖T i‖^2) * thermal m.H (remnant b ε (k/2)) β ^ 2 +
      8/k^2 * ∑ i, ‖comm (axial m.Q ε) (comm (axial m.Q ε) (T i))‖^2 := by
  rw [c.fixed m.hH m.hQ (Charged.zero.mpr (remnant_fixed b ε k)),Velocity.prepared,
    Real.sq_sqrt (by positivity),Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => (tail_thermal b ε β hk _).trans (add_le_add ?_ ?_)
  · rw [mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ thermal_nonneg (thermal_mul m.hH) 2)
      (by norm_num)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ thermal_nonneg (thermal_le_norm m.hH) 2)
    (by positivity)

end Squeezing.Velocity.Pointer
