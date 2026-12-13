module

public import Squeezing.WaveQuantumSpinLocality
public import Squeezing.WaveLocalizationInterpolation

@[expose] public section

/-!
# Deleting bonds incident to a finite set of spins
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

variable {s t : ℝ} {S : Finset ι} {v : T}

def Localized (A : Spins ι T) (S : Finset ι) (v : T) : Prop :=
  ∀ i, i ∉ S → ∀ a, Commute (A i a) v

def isolate (s : ℝ) (G : Bonds ι) (A : Spins ι T) (S : Finset ι) (t : ℝ)
    (i : ι) (a : Axis) : T := by
  classical
  exact if i ∈ S then 0 else solution s (remove G S) A t i a

def product (Z : Spins ι T) (xs : List (ι × Axis)) := (xs.map (fun z => Z z.1 z.2)).prod

theorem Localized.absent (h : Localized A S v) (G : Bonds ι) (a : Axis) :
    Commute (layer (remove G S) A a) v := by
  classical
  unfold layer component
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  intro j _
  by_cases hi : i ∈ S
  · simp [remove,hi,Commute.zero_left]
  by_cases hj : j ∈ S
  · simp [remove,hj,Commute.zero_left]
  exact ((h i hi a).mul_left (h j hj a)).smul_left _

theorem Localized.isolate (h : Localized A S v) (G : Bonds ι) (s t : ℝ) (i : ι) (a : Axis) :
    Commute (Spin.isolate s G A S t i a) v := by
  classical
  rw [Spin.isolate]
  split
  · exact Commute.zero_left _
  next hi =>
    have hg : Commute (generator s (remove G S) A) v :=
      (((h.absent G _).add_left (h.absent G _)).add_left (h.absent G _)).smul_left _
    rw [solution,conjugate_apply]
    exact (((hg.smul_left t).exp_left).mul_left (h i hi a)).mul_left (hg.smul_left (-t)).exp_left

theorem Localized.product (h : Localized A S v) (G : Bonds ι) (s t : ℝ)
    (xs : List (ι × Axis)) : Commute (Spin.product (Spin.isolate s G A S t) xs) v := by
  apply Commute.list_prod_left
  intro a ha
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
  exact h.isolate _ _ _ _ _

variable [PseudoMetricSpace ι] {C d p : ℝ}

def exposure (p : ℝ) (S : Finset ι) (xs : List (ι × Axis)) :=
  (xs.map (fun z => reach p S z.1)).sum

omit [Fintype ι] in
theorem exposure_nonneg (p : ℝ) (S : Finset ι) (xs : List (ι × Axis)) :
    0 ≤ exposure p S xs := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  exact reach_nonneg _ _ _

omit [Fintype ι] in
theorem reach_pair (p : ℝ) (i j k : ι) [DecidableEq ι] :
    reach p {i,j} k ≤ kernel p k i+kernel p k j := by
  by_cases h : i=j
  · subst i
    simp [reach,kernel_nonneg]
  simp [reach,h]

theorem exposure_sum (g : Growth ι C d) (hp : d < p) (xs : List (ι × Axis))
    [DecidableEq ι] :
    ∑ i, ∑ j, kernel p i j*exposure p {i,j} xs ≤ 2*xs.length*volume C d p^2 := by
  induction xs with
  | nil => simp [exposure]
  | cons z xs ih =>
    have he (S : Finset ι) : exposure p S (z::xs) = reach p S z.1+exposure p S xs := rfl
    simp only [he,mul_add,sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hh : ∑ i, ∑ j, kernel p i j*reach p {i,j} z.1 ≤ 2*volume C d p^2 := by
      apply le_trans _ (g.bond_source hp z.1)
      exact sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (reach_pair p _ _ _) (kernel_nonneg _ _ _)))
    linarith only [hh,ih]

variable [CompleteSpace T] [StarRing T] [CStarRing T] [StarModule ℂ T]

omit [CompleteSpace T] [StarModule ℂ T] [NormedAlgebra ℂ T] [Fintype ι] [PseudoMetricSpace ι] in
theorem product_norm (h : UnitBall A) (xs : List (ι × Axis)) : ‖product A xs‖ ≤ 1 := by
  induction xs with
  | nil =>
    change ‖(1:T)‖ ≤ 1
    have he : ‖star (1:T)*1‖ = ‖(1:T)‖ * ‖(1:T)‖ := CStarRing.norm_star_mul_self
    rw [star_one,one_mul] at he
    nlinarith only [he]
  | cons z xs ih =>
    change ‖A z.1 z.2 * product A xs‖ ≤ 1
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (h _ _)).trans ih)

omit [PseudoMetricSpace ι] in
theorem Physical.isolate_ball (h : Physical s A) (hg : Symmetric G) (S : Finset ι)
    (t : ℝ) : UnitBall (isolate s G A S t) := by
  intro i a
  unfold isolate
  split
  · simp
  exact h.norm (hg.remove S) _ _ _

theorem Physical.isolate_error (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (S : Finset ι) (ht : 0 ≤ t) (i : ι) (a : Axis) :
    ‖solution s G A t i a - isolate s G A S t i a‖ ≤
      Real.exp (speed K (budget C d p)*t)*reach p S i := by
  unfold isolate
  split
  · next hi =>
      rw [sub_zero]
      have hh := speed_pos hk (show 0 ≤ budget C d p from
        add_nonneg (volume_nonneg g.constant hp) (convolution_nonneg g.constant hp))
      exact (h.norm hg t i a).trans (one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp_iff.mpr (mul_nonneg hh.le ht)) (reach_active _ hi))
  exact h.deletion hg g hp hk hG S ht i a

theorem Physical.product_error (h : Physical s A) (hg : Symmetric G)
    (g : Growth ι C d) (hp : d < p) (hk : 0 ≤ K) (hG : Majorized G (kernel p) K)
    (S : Finset ι) (ht : 0 ≤ t) (xs : List (ι × Axis)) :
    ‖product (solution s G A t) xs - product (isolate s G A S t) xs‖ ≤
      Real.exp (speed K (budget C d p)*t)*exposure p S xs := by
  induction xs with
  | nil => simp [product,exposure]
  | cons z xs ih =>
    let Y := solution s G A t
    let Z := isolate s G A S t
    change ‖Y z.1 z.2*product Y xs-Z z.1 z.2*product Z xs‖ ≤
      _ * (reach p S z.1+exposure p S xs)
    rw [show Y z.1 z.2*product Y xs-Z z.1 z.2*product Z xs =
      (Y z.1 z.2-Z z.1 z.2)*product Z xs+Y z.1 z.2*(product Y xs-product Z xs)
        by rw [sub_mul,mul_sub]; abel,mul_add]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (product_norm (h.isolate_ball hg S t) xs)).trans (h.isolate_error hg g hp hk hG S ht _ _)))
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (h.norm hg t _ _)).trans ih)))

end Spin
end Squeezing.WaveQuantum
