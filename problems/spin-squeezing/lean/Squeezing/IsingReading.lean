module

public import Squeezing.IsingReciprocity

@[expose] public section

/-!
# Noise in the real and imaginary parts of the spin readout
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

namespace Angles
variable (d : Angles N)

def totalSlope (i : Fin N) := ∑ j, d.slope i j
def error (u v : ℝ) (i : Fin N) := u*d.totalSlope i+v

def signal (u v c : ℝ) (b : Config N) :=
  u*(∑ j, d.sine j b)+v*(∑ j, sign j b)-c
def normal (u : ℝ) (b : Config N) :=
  u*∑ j, sign j b * d.cosine j b
def power (u v c : ℝ) :=
  normSq (d.signal u v c) + normSq (d.normal u)

theorem sign_square (i : Fin N) (b : Config N) : sign i b ^ 2 = 1 := by
  cases h : b i <;> norm_num [sign,sgn,h]

theorem normal_coeff (i j : Fin N) :
    coeff {i} (fun b => sign j b * d.cosine j b) =
      if i=j then d.localX i else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [coeff,char,Finset.prod_singleton,←mul_assoc,←sq,sign_square,one_mul,
      d.expectation,ite_true]
  have he : trig (d.K j) {i,j} = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
    (by simp [d.diag])
  have hh := d.cosine_coeff j {i,j}
  rw [he,mul_zero] at hh
  rw [ite_eq_right hij,←hh]
  simp [coeff,char,hij,mul_assoc]

theorem response_normal (u : ℝ) (i : Fin N) :
    coeff {i} (d.normal u) = u*d.localX i := by
  unfold normal
  rw [coeff_scale,coeff_sum]
  simp [d.normal_coeff]

theorem linear (u v c : ℝ) (i : Fin N) :
    coeff {i} (d.signal u v c) = d.error u v i := by
  unfold signal
  rw [coeff_sub,coeff_const (Finset.singleton_nonempty _),sub_zero,coeff_add,
    coeff_scale,coeff_scale,coeff_sum,coeff_sum]
  simp [d.response,coeff_sign,error,totalSlope]

theorem signal_cubic (u v c : ℝ) {t : Three N} (h : different t) :
    triple d.localX t * coeff (sites t) (d.signal u v c) =
      -u * ∑ i, d.localX i * triple (d.slope i) t := by
  have hS := different_card h
  have hn : (sites t).Nonempty := Finset.card_pos.mp (by omega)
  have hz (i) : coeff (sites t) (sign i) = 0 := by
    rw [coeff_sign,ite_eq_right]
    intro he
    simp [he] at hS
  unfold signal
  rw [coeff_sub,coeff_const hn,sub_zero,coeff_add,coeff_scale,coeff_scale,
    coeff_sum,coeff_sum]
  simp only [hz,Finset.sum_const_zero,mul_zero,add_zero]
  rw [mul_left_comm,Finset.mul_sum]
  simp only [d.cubic h,Finset.sum_neg_distrib,mul_neg,neg_mul]

theorem normal_cost (u : ℝ) :
    u^2 * (∑ i, d.localX i ^ 2) ≤ normSq (d.normal u) := by
  simpa only [d.response_normal,mul_pow,←Finset.mul_sum] using first_bound (d.normal u)

theorem linear_cost (u v c : ℝ) :
    u^2 * (∑ i, d.localX i ^ 2) + ∑ i, d.error u v i ^ 2 ≤ d.power u v c := by
  have h := first_bound (d.signal u v c)
  simp only [d.linear] at h
  rw [power,add_comm]
  exact add_le_add h (d.normal_cost u)

end Angles

end Squeezing.Ising
