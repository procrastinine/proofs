import Kpz.ThermalState.Marginal

/-!
# Invariance of every finite marginal

Infinitesimal simultaneous spin rotations commute with identity
padding. Trace duality therefore preserves their invariants on every
subinterval, including a prefix of a single positive renewal block.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

variable {o : ℕ}

theorem free_invariant (he : η.h = toCfg h) (hi : Invariant V h) (β : ℝ) (n : ℕ) :
    SpinInvariant V (freeState η β n) := by
  intro a
  exact (commute_weight _ _ (η.HZ_comm_total (invariant_conserves_basis he hi a) 0 n)).smul_left _

theorem front_ad (q : One d) (A : Obs d n) (m : ℕ) :
    adM (sumSpin q (n+m)) (front n m A) = front n m (adM (sumSpin q n) A) := by
  rw [split_spin, ad_apply, Matrix.add_mul, Matrix.mul_add,
    (commute_parts A (sumSpin q m)).symm.eq, add_sub_add_right_eq_sub,
    ad_apply, map_sub, front_mul, front_mul]

theorem back_ad (q : One d) (A : Obs d m) (n : ℕ) :
    adM (sumSpin q (n+m)) (back n m A) = back n m (adM (sumSpin q m) A) := by
  rw [split_spin, ad_apply, Matrix.add_mul, Matrix.mul_add,
    (commute_parts (sumSpin q n) A).eq, add_sub_add_left_eq_sub,
    ad_apply, map_sub, back_mul, back_mul]

theorem window_ad (q : One d) (A : Obs d n) (h : o+n ≤ m) :
    adM (sumSpin q m) (padL d 0 m o n A) = padL d 0 m o n (adM (sumSpin q n) A) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_assoc] at hk
  subst m
  have he (B : Obs d n) :
      padL d 0 (o+(n+k)) o n B = back o (n+k) (front n k B) := by
    rw [back, front, pad_nested le_rfl (by omega), Nat.add_zero]
  rw [he, he, back_ad, front_ad]

omit [NeZero d] in
theorem ntr_ad_comm (P Q X : Obs d n) :
    ntr (P * adM Q X) = ntr (P*Q*X) - ntr (Q*P*X) := by
  rw [ad_apply, Matrix.mul_sub, ntr_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ntr_mul_comm _ Q, ← Matrix.mul_assoc]

theorem SpinInvariant.window {P : Obs d m} (hp : SpinInvariant V P) (h : o+n ≤ m)
    (a : Fin N) (A : Obs d n) :
    ntr (P * padL d 0 m o n (adM (sumSpin (V.T a) n) A)) = 0 := by
  rw [← window_ad _ _ h, ntr_ad_comm, (hp a).eq, sub_self]

theorem SpinInvariant.marginal {P : Obs d m} (hp : SpinInvariant V P) (h : o+n ≤ m) :
    SpinInvariant V (Block.marginal o n P) := by
  intro a
  rw [commute_iff_eq]
  apply ext_word
  intro x
  have he := hp.window h a (word x 0 n)
  rw [← marginal_eval, ntr_ad_comm] at he
  exact sub_eq_zero.mp he

theorem interval_marginal_invariant (he : η.h = toCfg h) (hi : Invariant V h) (β : ℝ)
    {j : ℕ} (h : o+n ≤ j+1) :
    SpinInvariant V (marginal o n (state η β j)) :=
  (interval_invariant he hi β j).marginal h

theorem free_marginal_invariant (he : η.h = toCfg h) (hi : Invariant V h) (β : ℝ)
    (h : o+n ≤ m) : SpinInvariant V (marginal o n (freeState η β m)) :=
  (free_invariant he hi β m).marginal h

end Kpz.ThermalState.Block
