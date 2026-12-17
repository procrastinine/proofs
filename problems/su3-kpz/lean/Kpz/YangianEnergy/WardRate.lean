import Kpz.YangianEnergy.WardCells
import Kpz.YangianEnergy.RingMean

/-!
# Polynomial costs in boundary estimates

On a ring of length L, exponential decay in a buffer of length s can
absorb any fixed power of L when s grows linearly with L. The same
property is preserved by finite sums and by the commutators in the
boost construction.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic Cells Kpz.ThermalState Kpz.ThermalState.Block

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

variable [NeZero m] {x : Flows} {s r : ℕ}

namespace Periodic

structure BufferRate where
  C : ℝ
  ρ : ℝ
  k : ℕ
  cost : 0 ≤ C
  pos : 0 < ρ
  decay : ρ < 1

namespace BufferRate

def bound (R : BufferRate) (s L : ℕ) := R.C * R.ρ^s * (L:ℝ)^R.k

lemma nonneg (R : BufferRate) (s L : ℕ) : 0 ≤ R.bound s L := by
  unfold bound
  have := R.cost
  have := R.pos
  positivity

def times (R : BufferRate) (a : ℝ) (k : ℕ) : BufferRate :=
  ⟨R.C * |a|, R.ρ,R.k+k,mul_nonneg R.cost (abs_nonneg _),R.pos,R.decay⟩

lemma times_eq (R : BufferRate) {a : ℝ} (ha : 0 ≤ a) (k s L : ℕ) :
    (R.times a k).bound s L = R.bound s L * (a * (L:ℝ)^k) := by
  simp only [times,bound,abs_of_nonneg ha,pow_add]
  ring

def plus (R D : BufferRate) : BufferRate :=
  ⟨R.C + D.C,max R.ρ D.ρ,max R.k D.k, add_nonneg R.cost D.cost,
    lt_max_of_lt_left R.pos,max_lt R.decay D.decay⟩

lemma plus_le (R D : BufferRate) (s : ℕ) :
    R.bound s L + D.bound s L ≤ (R.plus D).bound s L := by
  have h₀ : 1 ≤ (L:ℝ) := by exact_mod_cast NeZero.pos L
  have ht (U : BufferRate) (h : U.ρ ≤ max R.ρ D.ρ) (hk : U.k ≤ max R.k D.k) :
      U.bound s L ≤ U.C * max R.ρ D.ρ ^s * (L:ℝ)^(max R.k D.k) := by
    unfold bound
    have := U.cost
    have := U.pos
    have hmax : 0 < max R.ρ D.ρ := lt_of_lt_of_le U.pos h
    gcongr
  exact (add_le_add (ht R (le_max_left ..) (le_max_left ..))
    (ht D (le_max_right ..) (le_max_right ..))).trans_eq (by simp only [bound,plus]; ring)

def family {ι : Type*} (S : Finset ι) (R : ι → BufferRate) : BufferRate := by
  classical
  exact S.toList.foldr (fun i D => (R i).plus D) ⟨0,1/2,0,le_rfl,by norm_num,by norm_num⟩

theorem family_le {ι : Type*} (S : Finset ι) (R : ι → BufferRate) (s : ℕ) :
    ∑ i ∈ S, (R i).bound s L ≤ (family S R).bound s L := by
  classical
  rw [← Finset.sum_map_toList]
  unfold family
  induction S.toList with
  | nil => exact nonneg _ _ _
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.foldr_cons]
    exact (add_le_add_right ih _).trans (plus_le _ _ _)

theorem tends_zero (R : BufferRate) (m : ℕ) :
    Tendsto (fun n : ℕ => R.bound n (m*(n*32))) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one R.k R.pos.le R.decay).const_mul
    (R.C * ((m:ℝ)*32)^R.k)
  rw [mul_zero] at h
  convert h using 1
  funext n
  simp only [bound,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  ring

end BufferRate
end Periodic

namespace RationalSquare

variable (Q : RationalSquare V)

omit [NeZero d] in
theorem free_norm (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L] (hL : 4 ≤ L),
      ‖Q.freeCharge hL j‖ ≤ C * (L:ℝ)^(2*j+1) := by
  induction j with
  | zero =>
    refine ⟨2*‖Q.h8‖,by positivity,?_⟩
    intro L inst hL
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
    rw [freeCharge]
    refine (norm_sub_le ..).trans ((add_le_add (ring_norm hL _) (link_norm hL Q.h8 (-1))).trans ?_)
    have ht : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    rw [Nat.mul_zero,zero_add,pow_one]
    nlinarith [norm_nonneg Q.h8]
  | succ j ih =>
    obtain ⟨C,hc,hb⟩ := ih
    refine ⟨4*‖Q.h8‖*C,by positivity,?_⟩
    intro L inst hL
    rw [freeCharge,norm_smul,norm_neg,Complex.norm_I,one_mul,ad_apply]
    exact (norm_comm_le _ _).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (saw_norm hL Q.h8 (-1)) (by norm_num))
      (hb hL) (norm_nonneg _) (by positivity)).trans_eq (by
        rw [show 2*(j+1)+1 = 2+(2*j+1) by omega,pow_add]; ring))

end RationalSquare
end Kpz.Yangian
