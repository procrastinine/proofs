module

public import Squeezing.IsingKet
public import Squeezing.MixedSigns

@[expose] public section

/-!
# The spin operators in the phase basis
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

theorem flat (b : Config N) : ‖d.ket b‖^2 = law 0 b := by
  rw [ket,diagonal_apply,norm_mul,phase_norm,one_mul,law_fair]
  change ‖(((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
  simp [Config]

theorem unit : ‖d.ket‖ = 1 := by
  have hh : ‖d.ket‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [d.flat,law_total]
  nlinarith only [hh,norm_nonneg d.ket]

def Measured (A : Op N) (f g : Config N → ℝ) :=
  ∀ b : Config N, 2*(A d.ket b) = (f b + (g b : ℂ)*I)*d.ket b

theorem expectation_of {A : Op N} {f g : Config N → ℝ} (h : d.Measured A f g) :
    2*expval A d.ket = average (law 0) f := by
  rw [expval,PiLp.inner_apply,Complex.re_sum,average,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change 2*((A d.ket b)*star (d.ket b)).re = _
  rw [←Complex.re_ofReal_mul,Complex.ofReal_ofNat,←mul_assoc,h b,mul_assoc,
    mul_comm (d.ket b),show star (d.ket b) = (starRingEnd ℂ) (d.ket b) from rfl,
    ←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,d.flat]
  simp [mul_comm]

theorem power_of {A : Op N} {f g : Config N → ℝ} (h : d.Measured A f g) :
    4*‖A d.ket‖^2 = normSq f + normSq g := by
  rw [EuclideanSpace.norm_sq_eq,normSq,normSq,average,average,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he := congrArg (fun z : ℂ => ‖z‖^2) (h b)
  simp only [norm_mul,Complex.norm_ofNat,mul_pow,d.flat] at he
  rw [←Complex.normSq_eq_norm_sq ((f b:ℂ) + (g b:ℂ)*I)] at he
  simp [Complex.normSq_apply] at he
  linarith only [he]

theorem flip_trig (i : Fin N) (b : Config N) :
    d.ket (flip i b) =
      ((d.cosine i b:ℂ) + ((sign i b:ℂ)*d.sine i b)*I)*d.ket b := by
  rw [d.ket_flip,phase_trig]
  cases h : b i <;>
    simp [sign,sgn,h,cosine,sine,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem sum_coord (v : Fin N → Space N) (b : Config N) :
    (∑ i, v i) b = ∑ i, v i b :=
  map_sum (EuclideanSpace.proj b) v Finset.univ

theorem x_measured : d.Measured (jx N)
    (fun b => ∑ j, d.cosine j b) (fun b => ∑ j, sign j b * d.sine j b) := by
  intro b
  simp only [jx,sum_apply,sum_coord,Finset.mul_sum,Complex.ofReal_sum,
    Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change 2*((1/2:ℂ)*d.ket (flip i b)) = _
  rw [d.flip_trig,Complex.ofReal_mul]
  ring

theorem y_component (i : Fin N) (b : Config N) (u v : ℝ) :
    2 * transverseSite i u v d.ket b =
      ((((u*d.sine i b + v*sign i b):ℝ):ℂ) + (((-u*(sign i b*d.cosine i b)):ℝ):ℂ)*I) *
        d.ket b := by
  change 2*(Exchange.z b i * ((v:ℂ)*d.ket b + (-(u:ℂ)*I)*d.ket (flip i b))) = _
  rw [d.flip_trig]
  push_cast
  cases hb : b i <;> simp only [Exchange.z,sign,sgn,hb,Bool.false_eq_true,↓reduceIte,
    Complex.ofReal_neg,Complex.ofReal_one] <;> ring_nf <;> simp [Complex.I_sq]

theorem transverse_measured (u v : ℝ) :
    d.Measured (transverse N u v) (d.signal u v 0) (d.normal (-u)) := by
  intro b
  simp only [transverse,sum_apply,sum_coord,
    Finset.mul_sum,d.y_component]
  simp only [signal,normal,sub_zero,Finset.mul_sum,Complex.ofReal_sum,←Finset.sum_add_distrib,
    Finset.sum_mul]

theorem x_signal : 2*expval (jx N) d.ket = ∑ i, d.localX i := by
  rw [d.expectation_of d.x_measured,average_sum]
  exact Finset.sum_congr rfl fun i _ => d.expectation i

theorem measured_spin (u v : ℝ) : 2*expval (transverse N u v) d.ket =
    u * ∑ j, average (law 0) (d.sine j) := by
  rw [d.expectation_of (d.transverse_measured u v)]
  unfold signal
  simp only [sub_zero,average_add,average_scale,average_sum,sign,law_sign,
    Finset.sum_const_zero,mul_zero,add_zero]

theorem zero_z : expval (jz N) d.ket = 0 := by
  have hh := d.measured_spin 0 1
  rw [PathQuench.transverse_z] at hh
  linarith only [hh]

end Angles

end Squeezing.Ising
