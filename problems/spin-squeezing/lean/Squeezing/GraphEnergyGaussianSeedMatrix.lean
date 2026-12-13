module

public import Squeezing.GraphEnergyGaussianSeedCross
public import Squeezing.VelocityPointerGate

@[expose] public section

/-!
# Matrix elements of the clipped shear

In the simultaneous energy and charge basis the increment has the
raising matrix element times a chord of the frequency. Pairing with the
raising spin times the clipped charge gives the desired spectral average.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum
variable {N : ℕ} {m : Magnet N} {β r ε k : ℝ}


theorem entry_increment (b : m.Frame) (β r ε u : ℝ) (i j : b.ι) :
    b.entry (increment m β r ε u) i j =
      chord u (β/(r*ε)*(b.E j-b.E i)) * b.entry m.A i j := by
  rw [Magnet.Frame.entry,increment,smul_apply,inner_smul_right]
  change (-Complex.I / u) * b.entry (m.changeAt _) i j = _
  rw [b.change_entry,chord,mul_assoc u]
  ring

theorem cap_entry (b : m.Frame) (ε k : ℝ) (i j : b.ι) :
    b.entry (m.A*capped b ε k) i j = (clip k (ε*b.charge i):ℂ)*b.entry m.A i j := by
  rw [Magnet.Frame.entry,mul_apply_eq_comp,capped_level,map_smul,inner_smul_right]
  rfl

theorem increment_inner (b : m.Frame) (hβ : 0 < β) (hr : 0 < r) (he : 0 < ε) (k u : ℝ) :
    r*gibbs m.H (star (m.A*capped b ε k) * increment m β r ε u) β =
      chordCross (b.data hβ hr he).law k u := by
  rw [b.weighted,chordCross,Gibbs.average,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.entry_mul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b.entry_star,entry_increment,cap_entry,map_mul,Complex.conj_ofReal]
  let z := chord u (β/(r*ε)*(b.E j-b.E i))
  let x := clip k (ε*b.charge i)
  let a := b.entry m.A i j
  change r*(b.prob β i*((x:ℂ)*star a*(z*a)).re) =
    r*b.prob β i*‖a‖^2*(z.re*x)
  rw [show (x:ℂ)*star a*(z*a) = (x:ℂ)*(a*star a)*z by ring,Complex.star_def,
    Complex.mul_conj,←Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq]
  ring

theorem gate_tail (b : m.Frame) (ε β : ℝ) (hk : 0 < k) :
    thermal m.H (1-gate b ε k) β ≤ 2/k * thermal m.H (axial m.Q ε) β := by
  have := b.inhabited
  apply (sq_le_sq₀ thermal_nonneg (mul_nonneg (by positivity) thermal_nonneg)).mp
  rw [thermal_basis b.hE,mul_pow,thermal_basis b.hE,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (QuarticThermal.Distance.law_pos _ _ _).le
  have he : (1-gate b ε k) (b.B i) = (↑(1-ratio k (ε*b.charge i)):ℂ) • b.B i := by
    rw [sub_apply,one_apply_eq_self,gate_level,Complex.ofReal_sub,Complex.ofReal_one,
      sub_smul,one_smul]
  rw [he,axial_level,norm_smul,norm_smul,b.B.norm_eq_one,mul_one,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,←mul_pow]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2
  rcases le_total |ε*b.charge i| k with h|h
  · rw [ratio_one h,sub_self,abs_zero]; positivity
  have hh := ratio_le hk.le (ε*b.charge i)
  have ht := abs_sub (1:ℝ) (ratio k (ε*b.charge i))
  rw [abs_one] at ht
  exact ht.trans ((add_le_add_right hh _).trans
    ((show (1:ℝ)+1 = 2/k*k by field_simp; norm_num).le.trans
      (mul_le_mul_of_nonneg_left h (by positivity))))


end Squeezing.Velocity.Pointer.Seed
