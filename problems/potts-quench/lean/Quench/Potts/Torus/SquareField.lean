module

public import Quench.Potts.Torus.SquarePower
public import Quench.Matrices.GramExponential

/-!
# Exponential moments on a square block

The two orientations of a torus give two length comparisons. A
uniform field is kept fixed per site as either period is increased.
When the field is confined to an interior square, one pays only for
the unmarked rows and columns.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.SpinTorus

open Heat Real
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C]
    {n m k j L : ℕ} {l d Z ζ : ℝ} {P : Bulk l}

def fullField (P : Bulk l) (f : C → ℝ) (n m : ℕ) (t : ℝ) :=
  ∑ x : Fin m → Fin n → C, weight (scale P) (bond l) x *
    exp (∑ i, ∑ a, t * f (x i a))

def marked (P : Bulk l) (f : C → ℝ) (n m j : ℕ) (s : ℝ) :=
  if hn : n = 0 then 0 else if hm : m = 0 then 0 else
    let : NeZero n := ⟨hn⟩
    let : NeZero m := ⟨hm⟩
    ∑ x : Fin m → Fin n → C, weight (scale P) (bond l) x *
      exp (s * sample j (sample j f) x)

theorem marked_eq [NeZero n] [NeZero m] (P : Bulk l) (f : C → ℝ) (j : ℕ) (s : ℝ) :
    marked P f n m j s = ∑ x : Fin m → Fin n → C, weight (scale P) (bond l) x *
      exp (s * sample j (sample j f) x) := by
  rw [marked, dite_eq_right (NeZero.ne n), dite_eq_right (NeZero.ne m)]

theorem marked_full [NeZero n] (P : Bulk l) (f : C → ℝ) (s : ℝ) :
    marked P f n n n s = fullField P f n n (s / (n:ℝ)^2) := by
  rw [marked_eq, fullField]
  refine sum_congr rfl fun x _ => ?_
  congr 2
  simp only [sample, intervalMean, Fin.ofNat_val_eq_self, ← mul_sum]
  ring

theorem full_swap (P : Bulk l) (f : C → ℝ) (n m : ℕ) (t : ℝ) :
    fullField P f n m t = fullField P f m n t := by
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  rw [weight_swap, sum_comm]
  rfl

theorem marked_swap [NeZero n] [NeZero m] (P : Bulk l) (f : C → ℝ) (j : ℕ) (s : ℝ) :
    marked P f n m j s = marked P f m n j s := by
  rw [marked_eq, marked_eq]
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  rw [weight_swap, sample_swap]

variable [Nonempty C] (D : Calibrated C P)
include D

theorem full_extend [NeZero j] [NeZero m] (f : C → ℝ) (t : ℝ)
    (hZ : 1 ≤ Z) (ht : fullField P f n j t ≤ Z) (hj : j ≤ m) (hm : m ≤ L * j) :
    fullField P f n m t ≤ Z ^ (L+1) :=
  (gram n _ (bond_dual D)).extend_exponential (fun y => ∑ a, t * f (y a)) hZ ht hj hm

theorem full_square (f : C → ℝ) (t : ℝ) (hZ : 1 ≤ Z) (ht : fullField P f j j t ≤ Z)
    (hj : 0 < j) (hn : j ≤ n) (hu : n ≤ L * j) :
    fullField P f n n t ≤ Z ^ ((L+1)*(L+1)) := by
  let : NeZero j := ⟨hj.ne'⟩
  let : NeZero n := ⟨(hj.trans_le hn).ne'⟩
  rw [pow_mul]
  apply full_extend D _ _ (one_le_pow₀ hZ) _ hn hu
  rw [full_swap]
  exact full_extend D _ _ hZ ht hn hu

theorem marked_nonneg [NeZero n] [NeZero m] (f : C → ℝ) (j : ℕ) (s : ℝ) :
    0 ≤ marked P f n m j s := by
  rw [marked_eq]
  exact sum_nonneg fun x _ => mul_nonneg
    (weight_nonneg _ (bond_dual D) (bond_pos D.ang D.acute) x) (exp_pos _).le

theorem marked_shorten [NeZero n] [NeZero k] [NeZero m] (f : C → ℝ) (s : ℝ)
    (hj : 0 < j) (hk : j ≤ k) (hm : k ≤ m) :
    marked P f n m j s ≤ growth C P n ^ (m-k) * marked P f n k j s := by
  rw [marked_eq,marked_eq]
  exact (gram n _ (bond_dual D)).shorten_exponential
    (transfer_largest (ringVacuum C n) _ (bond_dual D) (bond_pos D.ang D.acute)) _ _ hj hk hm

theorem marked_step (f : C → ℝ) (s : ℝ) (hj : 0 < j) (hn : j ≤ n) :
    marked P f (n+1) (n+1) j s ≤
      growth C P (n+1) * growth C P n * marked P f n n j s := by
  let : NeZero n := ⟨(hj.trans_le hn).ne'⟩
  have ha := marked_shorten (n := n+1) D f s hj hn (Nat.le_succ n)
  have hb := marked_shorten (n := n) D f s hj hn (Nat.le_succ n)
  rw [show n.succ - n = 1 by omega, pow_one, marked_swap (m := n)] at ha
  rw [show n.succ - n = 1 by omega, pow_one] at hb
  rw [mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left hb (growth_pos D _).le)

theorem marked_power (hz : 0 ≤ ζ) (hd : 2*d < ζ)
    (h : Tendsto (fun n : ℕ => -(n:ℝ) * (ringVacuum C n).line.rate P) atTop (𝓝 d)) :
    ∃ W : ℝ, 0 < W ∧ ∀ (f : C → ℝ) (j n : ℕ) (s : ℝ), 0 < j → j ≤ n →
      marked P f n n j s ≤ W * ((n:ℝ)/j)^ζ * marked P f j j j s := by
  have hu (n : ℕ) (hn : 0 < n) : growth C P n ≤ exp (penalty C) := by
    have ht := growth_upper D hn 1
    rw [pow_one, Nat.cast_one,mul_one] at ht
    exact ht.trans (exp_le_exp.mpr (div_le_self (penalty_nonneg C) (by exact_mod_cast hn)))
  obtain ⟨W,hw,hW⟩ := Shortening.power_bound (penalty_nonneg C) hz hd
    (growth_pos D) hu (growth_limit D h)
  refine ⟨W,hw,fun f j n s hj hn => ?_⟩
  let : NeZero j := ⟨hj.ne'⟩
  exact hW j n hj hn (fun k => marked P f k k j s)
    (marked_nonneg D f j s) (fun _ => marked_step D f s hj)

end Quench.Potts.SpinTorus
end
