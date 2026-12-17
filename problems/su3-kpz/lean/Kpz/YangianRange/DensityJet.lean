import Kpz.YangianEnergy.Contact

/-!
# The first change in a local density

Conjugate a smooth matrix by a gate equal to the identity at zero.
If every derivative below order n commutes with that gate, the change
in order n+1 depends only on the first derivative of the gate and
the order n derivative of the matrix.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian.Periodic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {f g w : ℝ → Mat ι}

private lemma reversed_product (n : ℕ) (hw : Smooth w) (hf : Smooth f) :
    iteratedDeriv n (fun t => w t * f t) 0 =
      ∑ i ∈ range (n+1), (n.choose i : Mat ι) * iteratedDeriv (n-i) w 0 * iteratedDeriv i f 0 := by
  rw [iteratedDeriv_fun_mul (smooth_at hw n _) (smooth_at hf n _),
    ← sum_range_reflect (fun i => (n.choose i : Mat ι) * iteratedDeriv i w 0 *
       iteratedDeriv (n-i) f 0) (n+1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show n+1-1-i = n-i by omega, Nat.choose_symm hi', Nat.sub_sub_self hi']

lemma Same.first_change (h : Same n g f) (hg : Smooth g) (hf : Smooth f) (hw : Smooth w)
    (hw₀ : w 0 = 1) (he : ∀ t, g t * w t = w t * f t)
    (hc : ∀ i < n, ∀ t, Commute (w t) (iteratedDeriv i f 0)) :
    iteratedDeriv (n+1) g 0 = iteratedDeriv (n+1) f 0 +
      ((n+1 : ℕ) : ℂ) • adM (deriv w 0) (iteratedDeriv n f 0) := by
  have hu := congrArg (fun M => iteratedDeriv (n+1) M 0) (funext he)

  rw [reversed_product _ hw hf, iteratedDeriv_fun_mul (smooth_at hg (n+1) _)
    (smooth_at hw (n+1) _), sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ] at hu
  have hs : ∑ i ∈ range n, ((n+1).choose i : Mat ι) * iteratedDeriv i g 0 *
      iteratedDeriv (n+1-i) w 0 =
    ∑ i ∈ range n, ((n+1).choose i : Mat ι) * iteratedDeriv (n+1-i) w 0 *
      iteratedDeriv i f 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hp := mem_range.mp hi
    let Z := iteratedDeriv i f 0
    have hc' : (fun t => w t * Z) = (fun t => Z * w t) :=
      funext fun t => (hc i hp t).eq
    have hk := congrArg (fun M => iteratedDeriv (n+1-i) M 0) hc'

    have hL := iterated_linear (LinearMap.mulLeft ℝ Z) hw (n+1-i) 0
    have hR := iterated_linear (LinearMap.mulRight ℝ Z) hw (n+1-i) 0
    change iteratedDeriv (n+1-i) (fun t => Z * w t) 0 = Z * _ at hL
    change iteratedDeriv (n+1-i) (fun t => w t * Z) 0 = _ * Z at hR
    rw [hR, hL] at hk
    rw [h i hp.le, mul_assoc, mul_assoc, hk]
  rw [hs, add_assoc, add_assoc, add_right_inj] at hu
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.add_sub_cancel_left,
    Nat.choose_succ_self_right, iteratedDeriv_zero, iteratedDeriv_one, hw₀, h n le_rfl,
    mul_one, mul_assoc] at hu
  simp only [ad_apply, smul_sub, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  rw [← add_sub_assoc, eq_sub_iff_add_eq, add_comm]
  exact hu.trans (add_comm _ _)

end Kpz.Yangian.Periodic
