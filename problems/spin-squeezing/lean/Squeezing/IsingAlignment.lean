module

public import Squeezing.IsingVector

@[expose] public section

/-!
# A change of planar axes for a weighted graph state
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

namespace Angles
variable (d : Angles N)
open GuardHilbert Protection Conjecture
open Complex (I)

theorem scale_one : d.scale 1 = d := by
  simp [scale]

theorem z_eigenvalue (b : Config N) :
    ∑ i, Exchange.z b i = ((∑ i, sign i b : ℝ) : ℂ)/2 := by
  rw [Complex.ofReal_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : b i <;> norm_num [Exchange.z,h,sign,sgn]

theorem shift_H (t : ℝ) : (d.shift t).H = d.H + (t:ℂ) • jz N := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro b
  change (((d.shift t).energy b):ℂ) * v b =
      (d.energy b:ℂ) * v b + (t:ℂ)*((∑ i,Exchange.z b i)*v b)
  have he : (d.shift t).energy b = d.energy b+t*(∑ i, sign i b)/2 := by
    simp only [energy,shift,add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
    ring
  rw [he,z_eigenvalue]
  push_cast
  ring

theorem shift_witness (t q : ℝ) :
    squeezeWitness (d.shift t).ket q ↔ squeezeWitness d.ket q := by
  have he := FieldRotation.field_witness_iff d.H d.conserved t 1 q (plusX N)
  rwa [←d.shift_H t,quench,quench,scale_one,scale_one] at he

theorem shifted_y (t : ℝ) :
    2*expval (jy N) (d.shift t).ket =
      ∑ j, average (law 0) (fun b => Real.sin (d.angle j b+t)) := by
  have he (j : Fin N) (b : Config N) :
      (d.shift t).sine j b = Real.sin (d.angle j b+t) := by
    rw [sine,angle,shift,angle]
    simp only [add_right_comm (d.field j) t]
  rw [jy,measured_spin,one_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (average (law 0)) (funext (he j))

theorem align : ∃ t, expval (jy N) (d.shift t).ket = 0 := by
  let f (t : ℝ) := ∑ j, average (law 0) (fun b => Real.sin (d.angle j b+t))
  have h : Continuous f := by unfold f average; fun_prop
  have he : f Real.pi = -f 0 := by
    simp only [f,Real.sin_add_pi,add_zero,average,mul_neg,Finset.sum_neg_distrib]
  have hz : ∃ t, f t = 0 := by
    rcases le_total (f 0) 0 with h₁|h₁
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc Real.pi_pos.le h.continuousOn
        (show 0 ∈ Set.Icc (f 0) (f Real.pi) from ⟨h₁,by linarith only [he,h₁]⟩)
      exact ⟨t,ht⟩
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc' Real.pi_pos.le h.continuousOn
      (show 0 ∈ Set.Icc (f Real.pi) (f 0) from ⟨by linarith only [he,h₁],h₁⟩)
    exact ⟨t,ht⟩
  obtain ⟨t,ht⟩ := hz
  have hy : 2*expval (jy N) (d.shift t).ket = 0 := (d.shifted_y t).trans ht
  exact ⟨t,by linarith only [hy]⟩

theorem aligned_readout (hy : expval (jy N) d.ket = 0) (u v : ℝ) :
    d.power u v 0 = 4*variance (transverse N u v) d.ket := by
  have ht := d.measured_spin 1 0
  rw [←jy,hy,one_mul] at ht
  have hs : expval (transverse N u v) d.ket = 0 := by
    have he := d.measured_spin u v
    rw [←ht,mul_zero,mul_zero] at he
    linarith only [he]
  have hn : normSq (d.normal (-u)) = normSq (d.normal u) := by
    simp [normSq,normal]
  rw [SpinLimit.transverse_variance hs,d.power_of (d.transverse_measured u v),hn,power]

end Angles

end Squeezing.Ising
