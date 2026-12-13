module

public import Quench.FK.Regular
public import Quench.Potts.Torus.SquareRandomCluster

/-!
# A temporal permutation seam on the self-dual square torus

The two bonds from an odd vertex to its later row have opposite
orientations in the ordinary square grid. One uses the permutation
at the seam and the other its inverse.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Matrix FK

variable {C : Type*} {m n : ℕ} [NeZero m] [NeZero n]

def timeGauge (m n : ℕ) [NeZero m] (u : Equiv.Perm C)
    (e : Vertex m n × Bool) : Equiv.Perm C :=
  if e.2 then
    if e.1.1 then 1 else ((Twist.ring m u).link (e.1.2.1-1))⁻¹
  else if e.1.1 then (Twist.ring m u).link e.1.2.1 else 1

omit [NeZero n] in
theorem timeGauge_commute (u : Equiv.Perm C) (e : Vertex m n × Bool) :
    Commute (timeGauge m n u e) u := by
  have hc (i) : Commute ((Twist.ring m u).link i) u := by
    simp only [Twist.ring]
    split
    · exact Commute.refl _
    exact Commute.one_left _
  unfold timeGauge
  split_ifs
  · exact Commute.one_left _
  · exact (hc _).inv_left
  · exact hc _
  · exact Commute.one_left _

variable [Fintype C] [DecidableEq C]

def twistedStars (u : Equiv.Perm C) (x y : Array m n C) :=
  ∏ i, ∏ j, corners (x i j) (x i (j+1))
    ((Twist.ring m u).link i (x (i+1) j))
    ((Twist.ring m u).link i (x (i+1) (j+1))) (y i j)

omit [Fintype C] [DecidableEq C] [NeZero n] [NeZero m] in
theorem inverse_link (u : Equiv.Perm C) (x y : C) : x = u⁻¹ y ↔ u x = y :=
  u.eq_symm_apply

theorem twisted_stars [Nonempty C] (u : Equiv.Perm C) (x y : Array m n C) :
    ((grid m n).model C).twistWeight (timeGauge m n u) univ (fill m n C (x,y)) =
    twistedStars u x y := by
  let s := fill m n C (x,y)
  have he : ((grid m n).model C).twistWeight (timeGauge m n u) univ s =
      ∏ v, Grid.W (s v) (timeGauge m n u (v,false) (s ((grid m n).right v))) *
        Grid.W (s v) (timeGauge m n u (v,true) (s ((grid m n).up v))) := by
    rw [Model.twistWeight,Fintype.prod_prod_type]
    refine prod_congr rfl fun v _ => ?_
    rw [Fintype.prod_bool,mul_comm]
    rfl
  rw [he,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [Fintype.prod_prod_type]
  let g := (Twist.ring m u).link
  change (∏ i, ∏ j, Grid.W (y i j) (g i (x (i+1) (j+1))) * Grid.W (y i j) (x i (j+1))) *
    (∏ i, ∏ j, Grid.W (x i j) (y i j) * Grid.W (x i j) ((g (i-1))⁻¹ (y (i-1) j))) = _
  simp only [twistedStars,corners,prod_mul_distrib]
  rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin m))
    (fun i => ∏ j, Grid.W (x i j) ((g (i-1))⁻¹ (y (i-1) j)))]
  simp only [Equiv.coe_addRight,add_sub_cancel_right,Grid.W,δ,inverse_link,g]
  ac_rfl

variable {r : ℝ}

theorem eliminate_twisted (u : Equiv.Perm C) (x : Array m n C) (a : ℝ)
    (hq : q C * r^2 = 1) (hr : 0 < r) :
    Twist.weight (Twist.plain C (finRotate n)) (Twist.ring m u) a (a*r) x =
      ((a^2*r)^2)^(m*n) * ∑ y, twistedStars u x y := by
  obtain ⟨h,h'⟩ := dual hq hr
  have h₁ : (Twist.ring m u).next = finRotate m := rfl
  simp only [Twist.weight, Twist.plain, Equiv.Perm.one_apply,h₁,finRotate_apply,cell_real a h h',
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [← pow_mul,Nat.mul_comm n m]
  simp only [twistedStars,Fintype.prod_sum]

theorem twisted_grid [Nonempty C] (u : Equiv.Perm C) (a : ℝ)
    (hq : q C * r^2 = 1) (hr : 0 < r) (F : Array m n C → ℝ) :
    (∑ x, Twist.weight (Twist.plain C (finRotate n)) (Twist.ring m u) a (a*r) x * F x) =
      ((a^2*r)^2)^(m*n) *
        ((grid m n).model C).twistTotal (timeGauge m n u) univ
          (fun s => F (fun i j => s (even i j))) := by
  rw [Model.twistTotal,← Equiv.sum_comp (fill m n C),Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [eliminate_twisted u x a hq hr,mul_assoc,Finset.sum_mul]
  simp only [fill_even,twisted_stars]

def seamWord (u : Equiv.Perm C) (a r : ℝ) (f : C → ℝ) (i : Fin m) (j : Fin n) :=
  trace (relabel (Fin n) u * diagonal (fun x => f (x 0)) * transfer C n a r ^ i.val *
    diagonal (fun x => f (x j)) * transfer C n a r ^ (m-i.val))

def seamTotal (u : Equiv.Perm C) (a r : ℝ) (n m : ℕ) :=
  trace (relabel (Fin n) u * transfer C n a r ^ m)

variable [Nonempty C]

theorem seam_word (u : Equiv.Perm C) (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r)
    (f : C → ℝ) (i : Fin m) (j : Fin n) :
    seamWord u a r f i j = ((a^2*r)^2)^(m*n) *
      ((grid m n).model C).twistTotal (timeGauge m n u) univ
        (fun s => f (s (even 0 0))*f (s (even i j))) := by
  have he := Twist.array_two (Twist.plain C (finRotate n)) u a (a*r) f f i j
  rw [Twist.global_closure,Twist.site] at he
  refine he.trans ?_
  simp only [mul_assoc]
  exact twisted_grid u a hq hr (fun x => f (x 0 0)*f (x i j))

theorem seam_total (u : Equiv.Perm C) (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r) :
    seamTotal u a r n m = ((a^2*r)^2)^(m*n) *
      ((grid m n).model C).twistTotal (timeGauge m n u) univ (fun _ : Vertex m n → C => 1) := by
  have h := seam_word u a hq hr (fun _ => 1) (0 : Fin m) (0 : Fin n)
  simpa [seamWord,seamTotal,diagonal_one] using h

theorem seam_le (u : Equiv.Perm C) (hu : ∀ c d : C, ∃ k : ℕ, (u^k) c = d)
    (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r) {f : C → ℝ} (hf : ∑ c, f c = 0)
    (i : Fin m) (j : Fin n) :
    seamWord u a r f i j ≤ seamTotal u a r n m * spinVariance f * prob C (even i j) := by
  have h := ((grid m n).model C).free_seam_pair univ
    (Walk.free_of_transitive (timeGauge_commute u) hu) rfl (even 0 0) (even i j) hf
  rw [seam_word u a hq hr,seam_total u a hq hr,mul_assoc,mul_assoc]
  simpa only [prob,mul_assoc] using mul_le_mul_of_nonneg_left h
    (show 0 ≤ ((a^2*r)^2)^(m*n) by positivity)

theorem charged_inequality (u : Equiv.Perm C) (hu : ∀ c d : C, ∃ k : ℕ, (u^k) c = d)
    (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r) {f : C → ℝ} (hf : ∑ c, f c = 0)
    (i : Fin m) (j : Fin n) :
    (unmarked C a r n m - seamTotal u a r n m) * point a r f i j ≤
      (point a r f i j - seamWord u a r f i j) * unmarked C a r n m := by
  have h := seam_le u hu a hq hr hf i j
  have ht : 0 ≤ unmarked C a r n m := by
    rw [trace_grid C a hq hr]
    exact mul_nonneg (by positivity) (((grid m n).model C).Z_pos _ _).le
  rw [point_probability a hq hr hf i j]
  linarith only [mul_le_mul_of_nonneg_right h ht]

end Quench.Potts.SpinTorus
