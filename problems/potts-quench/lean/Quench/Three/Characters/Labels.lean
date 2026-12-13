module

public import Quench.Three.Characters.Phases
public import Quench.Three.FirstWindow

/-!
# The discrete labels of the limiting three-state spectrum

The chiral offsets give an integral grid for the bulk-subtracted
rate and momentum. A fixed short interval in the rate at a fixed
momentum therefore isolates at most one allowed label.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open FourPhase Spectral Real

structure Label where
  family : Index
  left : ℕ
  right : ℕ
  deriving DecidableEq

namespace Label

instance : Countable Label :=
  Function.Injective.countable (f := fun a : Label => (a.family,a.left,a.right)) (by
    rintro ⟨i,m,k⟩ ⟨j,r,s⟩
    simp)

variable (a b : Label)

def height : ℤ := 2*number a.family + 30*((a.left:ℤ)+a.right)
def spin : ℤ := (a.left:ℤ)-a.right
def rate : ℝ := π/15 * a.height
def momentum : ℝ := 2*π * a.spin
def chiralL : ℝ := rho a.family+a.left
def chiralR : ℝ := rho a.family+a.right

theorem rate_eq : a.rate = rateAt (rho a.family+1/30) a.left a.right := by
  unfold rate rateAt rho height
  push_cast
  ring

theorem energy : a.rate = 2*π*(a.chiralL+a.chiralR) := by
  rw [rate_eq,rateAt,chiralL,chiralR]
  ring

theorem shift : a.momentum = 2*π*(a.chiralL-a.chiralR) := by
  unfold momentum chiralL chiralR spin
  push_cast
  ring

theorem lower_rho : -(1/30) ≤ rho a.family := by
  have he : ∀ i : Index, -(1/30) ≤ rho i := by intro i;fin_cases i <;> norm_num [rho,number]
  exact he _

theorem lower : (a.left:ℝ)+a.right-1 ≤ a.rate := by
  rw [rate_eq,rateAt]
  have hr := mul_le_mul_of_nonneg_left a.lower_rho pi_pos.le
  nlinarith [pi_lt_four,pi_gt_three,Nat.cast_nonneg (α := ℝ) a.left,
    Nat.cast_nonneg (α := ℝ) a.right]

theorem momentum_bound : |a.momentum| ≤ a.rate+1 := by
  rw [a.energy,a.shift,abs_le,chiralL,chiralR]
  have hr := mul_le_mul_of_nonneg_left a.lower_rho pi_pos.le
  constructor
  · linarith [pi_lt_four,show 0 ≤ π*a.left by positivity]
  linarith [pi_lt_four,show 0 ≤ π*a.right by positivity]

theorem joint_injective (h : a.height = b.height) (hp : a.spin = b.spin) : a = b := by
  obtain ⟨i,m,n⟩ := a
  obtain ⟨j,r,s⟩ := b
  fin_cases i <;> fin_cases j <;> norm_num [height,spin,number] at h hp ⊢ <;> omega

theorem isolated (h : |a.rate-b.rate| ≤ 1/10) (hp : a.momentum = b.momentum) : a = b := by
  have hs : a.spin = b.spin := by
    exact_mod_cast (mul_left_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity) hp)
  apply a.joint_injective b _ hs
  by_contra hn
  have he : (1:ℝ) ≤ |(a.height:ℝ)-b.height| := by
    exact_mod_cast (show (1:ℤ) ≤ |a.height-b.height| by rw [le_abs]; omega)
  rw [rate,rate,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < π/15)] at h
  linarith [pi_gt_three,mul_le_mul_of_nonneg_left he pi_pos.le]

theorem finite_below (D : ℝ) : {a : Label | a.rate ≤ D}.Finite := by
  let s := Set.Iic (⌈D+1⌉₊)
  have hf : (Set.univ ×ˢ (s ×ˢ s) : Set (Index × ℕ × ℕ)).Finite :=
    Set.finite_univ.prod ((Set.finite_Iic _).prod (Set.finite_Iic _))
  refine (hf.image fun x => Label.mk x.1 x.2.1 x.2.2).subset ?_
  intro a ha
  have hd : a.rate ≤ D := ha
  have hb := a.lower
  have hc := Nat.le_ceil (D+1)
  refine ⟨(a.family,a.left,a.right),⟨Set.mem_univ _,?_,?_⟩,rfl⟩
  · exact_mod_cast (show (a.left:ℝ) ≤ ⌈D+1⌉₊ by linarith [Nat.cast_nonneg (α := ℝ) a.right])
  exact_mod_cast (show (a.right:ℝ) ≤ ⌈D+1⌉₊ by linarith [Nat.cast_nonneg (α := ℝ) a.left])

end Label

end Quench.Potts.Three.Modular
end
