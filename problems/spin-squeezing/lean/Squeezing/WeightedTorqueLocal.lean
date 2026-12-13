module

public import Squeezing.WeightedTorqueArray

@[expose] public section

/-!
# A local expression for a torque derivative

Commuting a quadratic interaction with a spin at site i gives one
field in each summand. Putting these fields on the right introduces a
correction on site i with coefficient Wᵢᵢ.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

open Sharp (bilinear)

theorem ad_left (F G : Op N) : ad F G = -ad G F := by
  rw [ad_eq,ad_eq,neg_sub]

theorem ad_sum_left {ι : Type} [Fintype ι] (F : ι → Op N) (G : Op N) :
    ad (∑ i, F i) G = ∑ i, ad (F i) G := by
  simp only [ad_eq,Finset.sum_mul,Finset.mul_sum,sum_sub_distrib]

theorem ad_scale_left (F G : Op N) (z : ℂ) : ad (z • F) G = z • ad F G := by
  rw [ad_left,map_smul,ad_left G,smul_neg,neg_neg]

theorem ad_add_left (F G H : Op N) : ad (F+G) H = ad F H + ad G H := by
  rw [ad_left,map_add,ad_left H F,ad_left H G,neg_add,neg_neg,neg_neg]

theorem ad_mul_left (F G H : Op N) : ad (F*G) H = ad F H*G + F*ad G H := by
  simp only [ad_eq,mul_sub,sub_mul,mul_assoc]
  abel

theorem ad_disjoint (A B : Single) {i j : Fin N} (h : i ≠ j) :
    ad (site A i) (site B j) = 0 := by
  rw [ad_eq,(sites_commute A B h).eq,sub_self]

def bracket (A B : Single) (i : Fin N) := ad (site A i) (site B i)

def remainder (A B C : Single) (i : Fin N) := ad (site A i) (bracket B C i)

theorem bracket_norm (ha : Axis A) (hb : Axis B) (i : Fin N) : ‖bracket A B i‖ ≤ 1 :=
  (site_bracket_norm ha hb i).trans (by norm_num)

theorem ad_norm {U V : Op N} (ha : ‖U‖ ≤ a) (hb : ‖V‖ ≤ b) : ‖ad U V‖ ≤ 2*a*b := by
  rw [ad_eq]
  refine (norm_sub_le _ _).trans ?_
  have h := (norm_mul_le U V).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have j := (norm_mul_le V U).trans (mul_le_mul hb ha (norm_nonneg _) ((norm_nonneg _).trans hb))
  linarith only [h,j]

theorem remainder_norm (ha : Axis A) (hb : Axis B) (hc : Axis C) (i : Fin N) :
    ‖remainder A B C i‖ ≤ 1 :=
  (ad_norm (ha.site_norm i) (bracket_norm hb hc i)).trans (by norm_num)

theorem commute_bracket (W : Mat N) (A B C : Single) (i : Fin N) :
    row A (W i) * bracket B C i = bracket B C i * row A (W i) +
      (W i i:ℂ) • remainder A B C i := by
  rw [add_comm,←sub_eq_iff_eq_add,←ad_eq,row,ad_sum_left]
  rw [sum_eq_single i]
  · rw [ad_scale_left]
    rfl
  · intro j _ hji
    rw [ad_scale_left,bracket,ad_eq (site B i),map_sub,ad_mul,ad_mul,
      ad_disjoint _ _ hji,ad_disjoint _ _ hji]
    simp
  exact fun h => False.elim (h (mem_univ i))

theorem ad_bilinear_site (hs : W.IsSymm) (A B C : Single) (i : Fin N) :
    ad (bilinear A B W) (site C i) =
      bracket A C i * row B (W i) + bracket B C i * row A (W i) +
        (W i i:ℂ) • remainder A B C i := by
  simp only [bilinear,ad_sum_left,ad_scale_left,ad_mul_left,smul_add,sum_add_distrib]
  rw [add_assoc,←commute_bracket]
  congr 1
  · rw [sum_eq_single i]
    · simp only [bracket,row,mul_sum,GibbsSymmetry.mul_scalar]
    · intro j _ hji
      simp [ad_disjoint _ _ hji]
    exact fun h => False.elim (h (mem_univ i))
  · rw [sum_comm,sum_eq_single i]
    · simp only [bracket,row,sum_mul,GibbsSymmetry.scalar_mul]
      exact sum_congr rfl fun j _ => by rw [hs.apply i j]
    · intro j _ hji
      simp [ad_disjoint _ _ hji]
    exact fun h => False.elim (h (mem_univ i))

theorem ad_row (T : Op N) (W : Mat N) (A : Single) (i : Fin N) :
    ad T (row A (W i)) = mixRows W (fun j => ad T (site A j)) i := by
  simp only [row,map_sum,map_smul,mixRows]

end Squeezing.WeightedTorque
