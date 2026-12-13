module

public import Quench.Potts.Torus.SquareTail

/-!
# Rectangular spin fields on a square array

Shortening either period is valid even for a mark supported
on a single column. A full column can also be lengthened by
the positive power inequality.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Filter Topology Heat Real
variable {C : Type*} [Fintype C] [DecidableEq C] {n m k j h L : ℕ}
  {l d Z ζ s : ℝ} {P : Bulk l} {f : C → ℝ}

def rectField (P : Bulk l) (f : C → ℝ) (n m j h : ℕ) (s : ℝ) :=
  if hn : n = 0 then 0 else if hm : m = 0 then 0 else
    let : NeZero n := ⟨hn⟩
    let : NeZero m := ⟨hm⟩
    ∑ x : Fin m → Fin n → C, weight (scale P) (bond l) x *
      exp (s * sample j (sample h f) x)

theorem rectField_eq [NeZero n] [NeZero m] (P : Bulk l) (f : C → ℝ) (j h : ℕ) (s : ℝ) :
    rectField P f n m j h s =
      ∑ x : Fin m → Fin n → C, weight (scale P) (bond l) x *
        exp (s * sample j (sample h f) x) := by
  rw [rectField,dite_eq_right (NeZero.ne n),dite_eq_right (NeZero.ne m)]

omit [Fintype C] [DecidableEq C] in
theorem rect_swap [NeZero n] [NeZero m] (j h : ℕ) (f : C → ℝ) (x : Fin m → Fin n → C) :
    sample j (sample h f) x = sample h (sample j f) (Twist.transposeArray (Fin m) (Fin n) C x) := by
  unfold sample
  rw [intervalMean_comm]
  rfl

theorem rectField_swap [NeZero n] [NeZero m] (P : Bulk l) (f : C → ℝ) (j h : ℕ) (s : ℝ) :
    rectField P f n m j h s = rectField P f m n h j s := by
  rw [rectField_eq,rectField_eq]
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  rw [weight_swap,rect_swap]

def columnField (P : Bulk l) (f : C → ℝ) (n m : ℕ) (t : ℝ) :=
  if hn : n = 0 then 0 else
    let : NeZero n := ⟨hn⟩
    ∑ x : Fin m → Fin n → C, weight (scale P) (bond l) x *
      exp (∑ i, t * f (x i 0))

theorem columnField_eq [NeZero n] (P : Bulk l) (f : C → ℝ) (m : ℕ) (t : ℝ) :
    columnField P f n m t = ∑ x : Fin m → Fin n → C, weight (scale P) (bond l) x *
      exp (∑ i, t * f (x i 0)) := by
  rw [columnField,dite_eq_right (NeZero.ne n)]

omit [Fintype C] [DecidableEq C] in
theorem sample_single [NeZero n] (f : C → ℝ) (x : Fin n → C) :
    sample 1 f x = f (x 0) := by
  simp [sample,intervalMean,Fin.ofNat_eq_cast]

theorem rect_column [NeZero n] [NeZero m] (P : Bulk l) (f : C → ℝ) (s : ℝ) :
    rectField P f n m m 1 s = columnField P f n m (s/m) := by
  rw [rectField_eq,columnField_eq]
  refine sum_congr rfl fun x _ => ?_
  simp only [sample,intervalMean,Fin.ofNat_val_eq_self,← mul_sum]
  simp [Fin.ofNat_eq_cast,div_eq_mul_inv,mul_assoc]

variable [Nonempty C] (D : Calibrated C P)
include D

theorem rectField_nonneg [NeZero n] [NeZero m] (f : C → ℝ) (j h : ℕ) (s : ℝ) :
    0 ≤ rectField P f n m j h s := by
  rw [rectField_eq]
  exact sum_nonneg fun x _ => mul_nonneg
    (weight_nonneg _ (bond_dual D) (bond_pos D.ang D.acute) x) (exp_pos _).le

theorem rectField_shorten [NeZero n] [NeZero k] [NeZero m] (f : C → ℝ) (h : ℕ) (s : ℝ)
    (hj : 0 < j) (hk : j ≤ k) (hm : k ≤ m) :
    rectField P f n m j h s ≤ growth C P n ^ (m-k) * rectField P f n k j h s := by
  rw [rectField_eq,rectField_eq]
  exact (gram n _ (bond_dual D)).shorten_exponential
    (transfer_largest (ringVacuum C n) _ (bond_dual D) (bond_pos D.ang D.acute)) _ _ hj hk hm

theorem rectField_step (f : C → ℝ) (s : ℝ)
    (hj : 0 < j) (hh : 0 < h) (hn : j ≤ n) (hk : h ≤ n) :
    rectField P f (n+1) (n+1) j h s ≤
      growth C P (n+1) * growth C P n * rectField P f n n j h s := by
  let : NeZero n := ⟨(hj.trans_le hn).ne'⟩
  have ha := rectField_shorten (n := n+1) D f h s hj hn (Nat.le_succ n)
  have hb := rectField_shorten (n := n) D f j s hh hk (Nat.le_succ n)
  rw [show n.succ - n = 1 by omega,pow_one,rectField_swap (m := n)] at ha
  rw [show n.succ - n = 1 by omega,pow_one,rectField_swap (m := n)] at hb
  rw [mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left hb (growth_pos D _).le)

theorem rectField_power (hz : 0 ≤ ζ) (hd : 2*d < ζ)
    (ht : Tendsto (fun n : ℕ => -(n:ℝ) * (ringVacuum C n).line.rate P) atTop (𝓝 d)) :
    ∃ W : ℝ, 0 < W ∧ ∀ (f : C → ℝ) (j h k n : ℕ) (s : ℝ), 0 < j → 0 < h → j ≤ k → h ≤ k →
      k ≤ n → rectField P f n n j h s ≤ W * ((n:ℝ)/k)^ζ * rectField P f k k j h s := by
  have hu (n : ℕ) (hn : 0 < n) : growth C P n ≤ exp (penalty C) := by
    have ht := growth_upper D hn 1
    rw [pow_one,Nat.cast_one,mul_one] at ht
    exact ht.trans (exp_le_exp.mpr (div_le_self (penalty_nonneg C) (by exact_mod_cast hn)))
  obtain ⟨W,hw,hW⟩ := Shortening.power_bound (penalty_nonneg C) hz hd
    (growth_pos D) hu (growth_limit D ht)
  refine ⟨W,hw,fun f j h k n s hj hh hk hk' hn => ?_⟩
  let : NeZero k := ⟨(hj.trans_le hk).ne'⟩
  let : NeZero n := ⟨((hj.trans_le hk).trans_le hn).ne'⟩
  exact hW k n (hj.trans_le hk) hn (fun i => rectField P f i i j h s)
    (rectField_nonneg D f j h s) (fun _ hi => rectField_step D f s hj hh (hk.trans hi) (hk'.trans hi))

end Quench.Potts.SpinTorus
