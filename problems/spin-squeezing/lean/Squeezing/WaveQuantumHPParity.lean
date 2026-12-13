module

public import Squeezing.WaveQuantumHPPhysical

@[expose] public section

/-!
# Number parity on the full spin space
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable [Fintype ι]

def parity (m : Config ι) : ℂ := (-1)^(∑ i, m i)

theorem parity_zero : parity (0 : Config ι) = 1 := by simp [parity]

theorem parity_norm (m : Config ι) : ‖parity m‖ = 1 := by simp [parity]

theorem occupancy_raise (i : ι) (m : Config ι) : ∑ j, raise i m j = (∑ j, m j)+1 := by
  classical
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ m (mem_univ i),raise_at]
  rw [Nat.add_assoc]
  congr 1
  apply sum_congr rfl
  intro j hj
  exact jump_other (Ne.symm (mem_erase.mp hj).1) (fun n => n+1) m

theorem parity_raise (i : ι) (m : Config ι) : parity (raise i m) = -parity m := by
  rw [parity,occupancy_raise,pow_succ,mul_neg_one,parity]

theorem parity_lower (i : ι) (m : Config ι) (h : 0 < m i) : parity (lower i m) = -parity m := by
  rw [←neg_neg (parity (lower i m)),←parity_raise,raise_lower _ _ h]

def reflect (ι : Type*) [Fintype ι] : Observable ι ℂ where
  toFun v m := parity m*v m
  map_add' u v := by funext m; simp [mul_add]
  map_smul' z v := by funext m; simp [mul_left_comm]

theorem reflect_apply (v : Config ι → ℂ) (m : Config ι) :
    reflect ι v m = parity m*v m := rfl

theorem reflect_realize (e : HilbertBasis (Config ι) ℂ E) :
    ∃ X, Realizes e (reflect ι) X ∧ ‖X‖ ≤ 1 := by
  apply realize _ _ zero_le_one
  intro v S
  simp only [reflect_apply,norm_mul,parity_norm,one_mul]
  exact coeff_limited e v S

theorem reflect_vacuum (h : Realizes e (reflect ι) X) : X (e 0) = e 0 := by
  classical
  apply coeff_injective e
  funext m
  rw [h.coeff_apply,reflect_apply,coeff_basis]
  by_cases hz : m=0
  · subst m
    rw [parity_zero,one_mul]
  rw [ite_eq_right hz,mul_zero]

theorem reflect_axial (M : ℕ) (i : ι) : Commute (reflect ι) (axial M i) := by
  apply LinearMap.ext
  intro v
  funext m
  rw [mul_apply_eq_comp,mul_apply_eq_comp,reflect_apply,axial_apply,axial_apply,
    reflect_apply,mul_left_comm]

def Anti {T : Type*} [Ring T] (P A : T) : Prop := P*A = -(A*P)

theorem reflect_plus (M : ℕ) (i : ι) : Anti (reflect ι) (plus M i) := by
  apply LinearMap.ext
  intro v
  funext m
  rw [mul_apply_eq_comp,LinearMap.neg_apply,Pi.neg_apply,mul_apply_eq_comp,
    reflect_apply,plus_apply,plus_apply,reflect_apply,parity_raise]
  ring

theorem reflect_minus (M : ℕ) (i : ι) : Anti (reflect ι) (minus M i) := by
  apply LinearMap.ext
  intro v
  funext m
  rw [mul_apply_eq_comp,LinearMap.neg_apply,Pi.neg_apply,mul_apply_eq_comp,
    reflect_apply,minus_apply,minus_apply,reflect_apply]
  by_cases h : m i = 0
  · simp [h,reverse_zero]
  rw [parity_lower _ _ (Nat.pos_of_ne_zero h)]
  ring

section
variable {T : Type*} [Ring T] {P U V : T}

theorem Anti.add (h : Anti P U) (h' : Anti P V) : Anti P (U+V) := by
  rw [Anti,mul_add,add_mul,h,h',neg_add]

theorem Anti.sub (h : Anti P U) (h' : Anti P V) : Anti P (U-V) := by
  rw [Anti,mul_sub,sub_mul,h,h']
  abel

theorem Anti.smul [Algebra ℂ T] (h : Anti P U) (z : ℂ) : Anti P (z • U) := by
  rw [Anti,mul_smul_comm,smul_mul_assoc,h,smul_neg]

theorem Anti.pair (h : Anti P U) (h' : Anti P V) : Commute P (U*V) := by
  change P*(U*V) = U*V*P
  rw [←mul_assoc,h,neg_mul,mul_assoc,h',mul_neg,neg_neg,mul_assoc]

end

theorem reflect_matrix (M : ℕ) (i : ι) {a : Axis} (ha : a ≠ .x) :
    Anti (reflect ι) (matrix M i a) := by
  apply Anti.smul
  cases a
  · contradiction
  · exact (reflect_plus M i).add (reflect_minus M i)
  exact ((reflect_plus M i).sub (reflect_minus M i)).smul _

end HP
end Spin
end Squeezing.WaveQuantum
