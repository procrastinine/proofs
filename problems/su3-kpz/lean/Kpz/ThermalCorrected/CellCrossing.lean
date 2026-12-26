import Kpz.ThermalCorrected.IntervalTail

/-!
# The last selected cut before a given site

The free density of an interval is a sum over the position of the last
selected cut up to a given site. The state before this cut is a density
ending at a selected cut. The next cell contains the given site, or it does
not fit into the prescribed interval. This is an exact identity for the
matrices. It follows by moving the site one step at a time.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalState.Block Kpz.Experiment
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {d n m a o N y : ℕ} [NeZero d] (η : Bond d) (β : ℝ) (T : Scale (Z η β))

/-- The cells beginning at y that end after o and not after N. -/
def crossing (m o N y : ℕ) : Finset (Cell m) :=
  (Cell.upTo m (N-y)).filter fun x => o < y+Cell.size x

lemma mem_crossing {x : Cell m} (hy : y ≤ N) :
    x ∈ crossing m o N y ↔ o < y+Cell.size x ∧ y+Cell.size x ≤ N := by
  rw [crossing,mem_filter,Cell.mem_upTo]
  omega

/-- The density after a selected cut at y, when no selected cut lies
between y and o. -/
def across (m n o N y : ℕ) : Obs d n :=
  ∑ x ∈ crossing m o N y, Cell.prob (law η β T) x •
      (cellAt η β n y x * free η β T n (y+Cell.size x) (n-(y+Cell.size x))) +
    beyond η β T m n y (n-y) (N-y)

variable {η β T}

private lemma across_start (hy : y ≤ N) (hn : N ≤ n) :
    across η β T m n y N y = free η β T n y (n-y) := by
  have hf : crossing m y N y = Cell.upTo m (N-y) :=
    filter_true_of_mem fun x _ => by have := Cell.lower x; omega
  rw [across,hf,free_expose (k:=n-y) (e:=N-y) η β T m (by omega) (by omega)]
  refine congrArg (· + _) (sum_congr rfl fun x hx => ?_)
  rw [show n-y-Cell.size x = n-(y+Cell.size x) by omega]

private lemma across_step (hy : y ≤ o) (ho : o+1 ≤ N) :
    across η β T m n o N y = across η β T m n (o+1) N y +
      ∑ x ∈ (Cell.upTo m (N-y)).filter (fun x => y+Cell.size x = o+1),
        Cell.prob (law η β T) x •
          (cellAt η β n y x * free η β T n (o+1) (n-(o+1))) := by
  have hf : crossing m o N y = crossing m (o+1) N y ∪
      (Cell.upTo m (N-y)).filter (fun x => y+Cell.size x = o+1) := by
    ext x
    rw [mem_union,mem_crossing (by omega),mem_crossing (by omega),mem_filter,Cell.mem_upTo]
    omega
  have hd : Disjoint (crossing m (o+1) N y)
      ((Cell.upTo m (N-y)).filter (fun x => y+Cell.size x = o+1)) := by
    rw [disjoint_left]
    intro x hx hx'
    have h₁ := ((mem_crossing (by omega)).mp hx).1
    have h₂ := (mem_filter.mp hx').2
    omega
  rw [across,hf,sum_union hd,across,add_right_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun x hx => ?_)
  rw [(mem_filter.mp hx).2]

private lemma last_cells (hao : a ≤ o) (ho : o+1 ≤ N) (hn : N ≤ n) :
    ∑ y ∈ Ico a (o+1), selected η β T m n a (y-a) *
        ∑ x ∈ (Cell.upTo m (N-y)).filter (fun x => y+Cell.size x = o+1),
          Cell.prob (law η β T) x •
            (cellAt η β n y x * free η β T n (o+1) (n-(o+1))) =
      selected η β T m n a (o+1-a) * free η β T n (o+1) (n-(o+1)) := by
  rw [selected_last (k:=o+1-a) η β T (by omega) (by omega),Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_sigma']
  symm
  refine sum_nbij' (fun x => ⟨o+1-Cell.size x,x⟩) (fun z => z.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h₁ := Cell.mem_upTo.mp hx
    have h₂ := Cell.lower x
    refine mem_sigma.mpr ⟨mem_Ico.mpr (by dsimp only; omega),mem_filter.mpr ⟨?_,?_⟩⟩
    · rw [Cell.mem_upTo]
      dsimp only
      omega
    · dsimp only
      omega
  · rintro ⟨y,x⟩ hz
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hz
    have h₃ := (mem_filter.mp h₂).2
    have h₄ := mem_Ico.mp h₁
    dsimp only at h₃ h₄ ⊢
    rw [Cell.mem_upTo]
    omega
  · intro x _
    rfl
  · rintro ⟨y,x⟩ hz
    have h₃ := (mem_filter.mp (mem_sigma.mp hz).2).2
    dsimp only at h₃ ⊢
    rw [show o+1-Cell.size x = y by omega]
  · intro x hx
    have h₁ := Cell.mem_upTo.mp hx
    dsimp only
    rw [show o+1-Cell.size x-a = o+1-a-Cell.size x by omega,
      show a+(o+1-a-Cell.size x) = o+1-Cell.size x by omega,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_assoc]

/-- Decomposition of a free interval at the last selected cut up to o. -/
theorem free_crossing (m : ℕ) (hao : a ≤ o) (ho : o < N) (hn : N ≤ n) :
    free η β T n a (n-a) =
      ∑ y ∈ Ico a (o+1), selected η β T m n a (y-a) * across η β T m n o N y := by
  induction o, hao using Nat.le_induction with
  | base =>
    rw [Nat.Ico_succ_singleton,sum_singleton,Nat.sub_self,selected_zero η β T (by omega),
      Matrix.one_mul,across_start (by omega) hn]
  | succ o hao ih =>
    rw [ih (by omega),sum_congr rfl fun y hy =>
      (congrArg (_ * ·) (across_step (T:=T) (m:=m) (n:=n) (N:=N) (o:=o)
        (by have := mem_Ico.mp hy; omega) (by omega))).trans (Matrix.mul_add ..),
      sum_add_distrib,last_cells hao (by omega) hn,sum_Ico_succ_top (by omega : a ≤ o+1),
      across_start (by omega) hn]

variable (R : Cluster.Rates (law η β T) m)

/-- The total mass after the last selected cut decays in the distance from
this cut to the given site. -/
theorem across_weighted (hy : y ≤ o) (ho : o ≤ N) (hn : N ≤ n) :
    ∃ w, w ≤ (R.excess + ((law η β T).c+(law η β T).K)*R.cellMass) *
        Real.exp (-(R.c*(o-y:ℕ))) ∧
      Weighted y n w (across η β T m n o N y) := by
  obtain ⟨u,hu,hB⟩ := beyond_weighted (n:=n) (a:=y) (k:=n-y) (e:=N-y) η β T R
    (by omega) (by omega)
  rw [show y+(n-y) = n by omega] at hB
  have hc := add_nonneg (law η β T).cpos.le (law η β T).bound
  refine ⟨_,?_,(Weighted.sum fun x hx => ((cellAt_weighted η β
    (by have := (mem_crossing (o:=o) (by omega)).mp hx; omega)).mul (by
      have h := free_weighted (n:=n) (a:=y+Cell.size x) (k:=n-(y+Cell.size x)) η β T
        (by have := (mem_crossing (o:=o) (by omega)).mp hx; omega)
      rwa [show y+Cell.size x+(n-(y+Cell.size x)) = n by
        have := (mem_crossing (o:=o) (by omega)).mp hx; omega] at h)
      (Nat.le_add_right ..) (by have := (mem_crossing (o:=o) (by omega)).mp hx; omega)).smul
        (Cell.positive (law η β T) x).le).add hB⟩
  have h₁ := R.long_mass (e:=o-y) (crossing m o N y)
    (fun x hx => by have := (mem_crossing (o:=o) (by omega)).mp hx; omega)
  have h₂ : ∑ x ∈ crossing m o N y, Cell.prob (law η β T) x *
      (1*(law η β T).u (n-(y+Cell.size x))) ≤
      ((law η β T).c+(law η β T).K) * (R.cellMass * Real.exp (-(R.c*(o-y:ℕ)))) := by
    refine le_trans (sum_le_sum fun x _ => ?_)
      ((Finset.sum_mul ..).symm.trans_le ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left h₁ hc)))
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left ((law η β T).upper _) (Cell.positive _ x).le
  have h₃ : R.excess * Real.exp (-(R.c*(N-y:ℕ))) ≤ R.excess * Real.exp (-(R.c*(o-y:ℕ))) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left ?_ R.tilt.le))) R.excess_nonneg
    exact_mod_cast (by omega : o-y ≤ N-y)
  exact (add_le_add h₂ (hu.trans h₃)).trans_eq (by ring)

end Kpz.ThermalTransport.FiniteRow.Renewal
