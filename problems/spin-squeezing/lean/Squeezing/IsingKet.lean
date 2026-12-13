module

public import Squeezing.IsingFinite
public import Squeezing.FieldRotation
public import Squeezing.SpinLimit

@[expose] public section

/-!
# The actual state after diagonal spin interactions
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

def forms (K : Fin N → Fin N → ℝ) (b : Config N) (i : Fin N) :=
  ∑ j, K i j * sign j b

def quadratic (K : Fin N → Fin N → ℝ) (b : Config N) :=
  ∑ i, sign i b * forms K b i

def energy (b : Config N) := (∑ i, d.field i*sign i b)/2 + quadratic d.K b/4
def H : Op N := diagonal (fun b => (d.energy b : ℂ))
def ket : Space N := diagonal (fun b => phase (-d.energy b)) (plusX N)
def scale (t : ℝ) : Angles N where
  K i j := t*d.K i j
  diag i := by simp [d.diag]
  symm i j := by rw [d.symm i j]
  field i := t*d.field i

def shift (t : ℝ) : Angles N := {d with field := fun i => d.field i + t}

theorem hermitian : d.H.toLinearMap.IsSymmetric :=
  diagonal_symmetric _ (by simp)

theorem conserved : Commute d.H (jz N) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro b
  change (d.energy b:ℂ) * ((∑ i,Exchange.z b i)*v b) =
    (∑ i,Exchange.z b i) * ((d.energy b:ℂ)*v b)
  ring

theorem energy_scale (t : ℝ) (b : Config N) :
    (d.scale t).energy b = t*d.energy b := by
  have he (i : Fin N) : forms (d.scale t).K b i = t*forms d.K b i := by
    simp only [scale,forms,mul_assoc,←Finset.mul_sum]
  simp only [energy,quadratic,he]
  simp only [scale,mul_assoc,mul_left_comm (sign _ _) t,←Finset.mul_sum]
  ring

theorem evolution (t : ℝ) (v : Space N) :
    schrodinger d.H t v = diagonal (fun b => phase (-((d.scale t).energy b))) v := by
  apply PiLp.ext
  intro b
  have he := diagonal_coordinate d.H (EuclideanSpace.proj b) (d.energy b)
    (fun _ => rfl) v t
  refine he.trans ?_
  change _ = phase (-((d.scale t).energy b)) * v b
  rw [d.energy_scale,phase]
  push_cast
  congr 2
  ring

theorem quench (t : ℝ) : schrodinger d.H t (plusX N) = (d.scale t).ket :=
  d.evolution _ _

theorem sign_flip (i j : Fin N) (b : Config N) :
    sign j (flip i b) = sign j b - (if j=i then 2*sign i b else 0) := by
  by_cases h : j=i
  · subst j
    cases hb : b i <;> norm_num [sign,sgn,ChainOperators.flip,hb]
  simp [sign,sgn,ChainOperators.flip,h]

theorem sum_flip (f : Fin N → ℝ) (i : Fin N) (b : Config N) :
    ∑ j, f j * sign j (flip i b) = (∑ j, f j * sign j b) - f i*(2*sign i b) := by
  simp only [sign_flip,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem quadratic_flip (i : Fin N) (b : Config N) :
    quadratic d.K (flip i b) = quadratic d.K b - 4*sign i b*forms d.K b i := by
  have he (j) : forms d.K (flip i b) j = forms d.K b j - d.K j i*(2*sign i b) :=
    sum_flip (d.K j) i b
  have h₁ : (∑ j, sign j (flip i b) * forms d.K b j) =
      quadratic d.K b - forms d.K b i*(2*sign i b) := by
    simpa only [quadratic,mul_comm (forms d.K b _) (sign _ _)] using sum_flip (forms d.K b) i b
  have h₂ : (∑ j, sign j (flip i b) * d.K j i) = forms d.K b i := by
    have hx := sum_flip (d.K i) i b
    rw [d.diag,zero_mul,sub_zero] at hx
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) hx
    rw [d.symm i j,mul_comm]
  conv_lhs => rw [quadratic]
  simp only [he,mul_sub,Finset.sum_sub_distrib]
  rw [h₁,show (∑ j, sign j (flip i b) * (d.K j i * (2*sign i b))) =
      (∑ j, sign j (flip i b)*d.K j i)*(2*sign i b) by
    simp only [Finset.sum_mul,mul_assoc],h₂]
  ring

theorem energy_flip (i : Fin N) (b : Config N) :
    -(d.energy (flip i b)) = sign i b*d.angle i b + -(d.energy b) := by
  rw [energy,energy,sum_flip,d.quadratic_flip,angle,forms]
  ring

theorem ket_flip (i : Fin N) (b : Config N) :
    d.ket (flip i b) = phase (sign i b * d.angle i b)*d.ket b := by
  rw [ket,diagonal_apply,diagonal_apply,d.energy_flip,phase_add,mul_assoc]
  rfl

end Angles

end Squeezing.Ising
