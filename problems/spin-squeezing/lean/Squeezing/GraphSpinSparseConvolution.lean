module

public import Squeezing.GraphSpinSparseShell

@[expose] public section

/-!
# A sparse convolution estimate with separate near and far bounds
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange TowerIdentity
open scoped InnerProductSpace

variable {N l k R : ℕ} {B : Mat N} {b : ℝ} {I J : Finset (Fin N)}

open Finset
open GraphEnergy.Torus (Point radius weight weight_nonneg weight_square mass mass_pos mass_lower
  profile_apply inside inside_full shell dyadic ratio ratio_below ratio_above ratio_power
  rising depth depth_lower site_count site_count_real lower lower_pos side_two side_pos)
variable {d L : ℕ} [NeZero L] {p q r x y a Jz J : ℝ}

def kernel (e : Fin N ≃ Point d L) (f : Point d L → ℝ) : Mat N :=
  Matrix.of fun i j => f (e i-e j)

theorem kernel_mass (e : Fin N ≃ Point d L) (f : Point d L → ℝ) (hf : ∀ x, 0 ≤ f x)
    (I : Finset (Fin N)) : ‖field (kernel e f) I‖ ≤ (∑ x, f x) * Real.sqrt I.card := by
  apply field_mass (sum_nonneg fun _ _ => hf _) (fun _ _ => hf _)
  · intro i
    exact (Fintype.sum_equiv (e.trans (Equiv.subLeft (e i))) _ f fun _ => rfl).le
  intro j
  exact (Fintype.sum_equiv (e.trans (Equiv.subRight (e j))) _ f fun _ => rfl).le

theorem kernel_energy (e : Fin N ≃ Point d L) (f : Point d L → ℝ)
    (I : Finset (Fin N)) :
    ‖field (kernel e f) I‖ ≤ Real.sqrt (∑ x, f x^2) * I.card := by
  apply field_energy (sum_nonneg fun _ _ => sq_nonneg _)
  intro j
  exact (Fintype.sum_equiv (e.trans (Equiv.subRight (e j))) _ (fun x => f x^2)
    fun _ => rfl).le

def near (p r : ℝ) (x : Point d L) := if radius x ≤ r then weight p x else 0

def far (p r : ℝ) (x : Point d L) := if radius x ≤ r then 0 else weight p x

theorem near_nonneg (p r : ℝ) (x : Point d L) : 0 ≤ near p r x := by
  unfold near
  split
  · exact weight_nonneg _ _
  exact le_rfl

theorem near_sum (d L : ℕ) [NeZero L] (p r : ℝ) :
    ∑ x : Point d L, near p r x = inside d L p r := by
  rw [inside,Torus.ball,sum_filter]
  rfl

theorem far_sum (d L : ℕ) [NeZero L] (p r : ℝ) :
    ∑ x : Point d L, far p r x^2 = mass d L (2*p) - inside d L (2*p) r := by
  rw [←near_sum,mass,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold far near
  split <;> simp [weight_square]

theorem kernel_split (e : Fin N ≃ Point d L) (p r : ℝ) :
    Torus.profile e p = (mass d L p)⁻¹ • (kernel e (near p r) + kernel e (far p r)) := by
  apply Matrix.ext
  intro i j
  rw [profile_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,div_eq_inv_mul]
  simp only [kernel,Matrix.of_apply,near,far]
  split <;> simp

theorem convolution (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p)
    (r : ℝ) (I : Finset (Fin N)) :
    ‖field (Torus.profile e p) I‖ ≤
      (inside d L p r * Real.sqrt I.card +
        Real.sqrt (mass d L (2*p) - inside d L (2*p) r) * I.card) / mass d L p := by
  have hm := mass_pos hd hL hp
  rw [kernel_split e p r,field_smul,field_add,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hm),div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (inv_pos.mpr hm).le
  rw [←near_sum,←far_sum]
  exact add_le_add (kernel_mass _ _ (near_nonneg _ _) _) (kernel_energy _ _ _)

theorem convolution_bound (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (hp' : p < d) (hs : (d:ℝ) < 2*p) (hr : 1 ≤ r)
    (hi : (I.card:ℝ) ≤ x) :
    ‖field (Torus.profile e p) I‖ ≤
      (innerConstant d p * r^((d:ℝ)-p) * Real.sqrt x +
        Real.sqrt (outerConstant d (2*p) * r^((d:ℝ)-2*p)) * x) / mass d L p := by
  have ha := inner_pos hp'
  have hb := zero_lt_one.trans_le hr
  refine (convolution e hd hL hp r I).trans
    (div_le_div_of_nonneg_right (add_le_add ?_ ?_) (mass_pos hd hL hp).le)
  · exact mul_le_mul (inside_bound d L hp hp' hr) (Real.sqrt_le_sqrt hi)
      (Real.sqrt_nonneg _) (by positivity)
  exact mul_le_mul (Real.sqrt_le_sqrt (outside_bound d L hs hr)) hi
    (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

end Squeezing.GraphSpin.Sparse
