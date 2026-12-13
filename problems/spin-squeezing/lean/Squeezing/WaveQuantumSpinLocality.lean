module

public import Squeezing.WaveQuantumSpinComparison

@[expose] public section

/-!
# Uniform Lieb–Robinson estimates for algebraically decaying spin couplings
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open NormedSpace
open Complex (I)
variable {ι : Type*} [Fintype ι] {T : Type*} [NormedRing T] [NormedAlgebra ℂ T]
local instance : NormedAlgebra ℝ T := NormedAlgebra.restrictScalars ℝ ℂ T
open WaveLocalization
variable {G U : Bonds ι} {A B : Spins ι T}
variable {F : ι → ι → ℝ} {W : ι → ℝ} {K M P : ℝ}

variable [PseudoMetricSpace ι] {C d p s t : ℝ} {S : Finset ι}

def reach (p : ℝ) (S : Finset ι) (i : ι) := ∑ j ∈ S, kernel p i j

def budget (C d p : ℝ) := volume C d p + convolution C d p

omit [Fintype ι] in
theorem reach_nonneg (p : ℝ) (S : Finset ι) (i : ι) : 0 ≤ reach p S i :=
  sum_nonneg (fun _ _ => kernel_nonneg _ _ _)

omit [Fintype ι] in
theorem reach_active (p : ℝ) {i : ι} (hi : i ∈ S) : 1 ≤ reach p S i := by
  apply le_trans _ (single_le_sum (f:=kernel p i) (fun j _ => kernel_nonneg _ _ _) hi)
  simp [kernel,radius]

theorem spatial_profile (g : Growth ι C d) (hp : d < p) (hS : S.Nonempty) :
    Profile (kernel p) (reach p S) (budget C d p) := by
  have hs := g.schur hp
  refine ⟨fun i => sum_pos (fun j _ => kernel_pos _ _ _) hS,hs.nonneg,
    add_nonneg hs.positive (convolution_nonneg g.constant hp),?_⟩
  intro i
  rw [budget,add_mul]
  simp only [mul_add,sum_add_distrib]
  apply add_le_add
  · rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (hs.row i) (reach_nonneg _ _ _)
  simp only [reach,mul_sum]
  rw [sum_comm]
  exact sum_le_sum (fun j _ => g.convolve hp i j)

def remove (G : Bonds ι) (S : Finset ι) : Bonds ι := by
  classical
  exact fun a i j => if i ∈ S ∨ j ∈ S then 0 else G a i j

omit [Fintype ι] [PseudoMetricSpace ι] in
theorem Symmetric.remove (hg : Symmetric G) (S : Finset ι) : Symmetric (Spin.remove G S) := by
  classical
  intro a i j
  unfold Spin.remove
  simp only [or_comm,hg a i j]

omit [Fintype ι] in
theorem removed_cost (hg : Majorized G (kernel p) K) (S : Finset ι) (a : Axis) (i j : ι) :
    |G a i j-remove G S a i j| ≤ K*kernel p i j*(reach p S i+reach p S j) := by
  classical
  have hz := (abs_nonneg _).trans (hg a i j)
  have hi := reach_nonneg p S i
  have hj := reach_nonneg p S j
  unfold remove
  split
  · next h =>
      rw [sub_zero]
      apply (hg a i j).trans
      apply le_mul_of_one_le_right hz
      rcases h with h|h
      · exact (reach_active p h).trans (le_add_of_nonneg_right hj)
      exact (reach_active p h).trans (le_add_of_nonneg_left hi)
  rw [sub_self,abs_zero]
  exact mul_nonneg hz (add_nonneg hi hj)

omit [Fintype ι] in
theorem majorized_xxz {J U : ι → ι → ℝ} (hp : 0 ≤ p) (hk : 0 ≤ K)
    (h : ∀ i j, |J i j|+|U i j| ≤ K*(1+dist i j)^(-p)) :
    Majorized (xxz J U) (kernel p) K := by
  intro a i j
  have hh : |J i j|+|U i j| ≤ K*kernel p i j := (h i j).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (radius_pos le_rfl j i)
      (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left zero_le_one))
      (neg_nonpos.mpr hp)) hk)
  cases a <;> simp only [xxz] <;> linarith only [hh,abs_nonneg (J i j),abs_nonneg (U i j)]

variable [CompleteSpace T] [StarRing T] [CStarRing T] [StarModule ℂ T]

theorem Physical.deletion (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (S : Finset ι) (ht : 0 ≤ t) (i : ι) (a : Axis) :
    ‖solution s G A t i a - solution s (remove G S) A t i a‖ ≤
      Real.exp (speed K (budget C d p)*t)*reach p S i := by
  rcases S.eq_empty_or_nonempty with he|he
  · subst S
    simp [reach,show remove G ∅ = G by funext a i j; simp [remove]]
  apply Motion.compare (spatial_profile g hp he) hk hG (removed_cost hG S)
    (h.motion hg) (h.motion (hg.remove S)) _ ht i a
  funext j b
  rw [solution_zero,solution_zero]

theorem Physical.commutator (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (j : ι) (v : T) (hn : ‖v‖ ≤ 1)
    (hv : ∀ i, i ≠ j → ∀ a, Commute (A i a) v)
    (ht : 0 ≤ t) (i : ι) (a : Axis) :
    ‖bracket (solution s G A t i a) v‖ ≤
      4*Real.exp (speed K (budget C d p)*t)*kernel p i j := by
  classical
  have h0 (l : ι) (b : Axis) : ‖bracket (solution s G A 0 l b) v‖ ≤ 2*reach p {j} l := by
    rw [solution_zero,bracket]
    by_cases he : l = j
    · subst l
      have hm := h.bounded j b
      have hh := (norm_sub_le _ _).trans (add_le_add (norm_mul_le (A j b) v)
        (norm_mul_le v (A j b)))
      linarith only [hh,reach_active p (mem_singleton_self j),
        (mul_le_of_le_one_left (norm_nonneg v) hm).trans hn]
    rw [(hv l he b).eq,sub_self,norm_zero]
    exact mul_nonneg (by norm_num) (reach_nonneg _ _ _)
  simpa [reach] using Motion.bracket (spatial_profile g hp (singleton_nonempty j)) hk hG
    (h.motion hg) v h0 ht i a

end Spin
end Squeezing.WaveQuantum
