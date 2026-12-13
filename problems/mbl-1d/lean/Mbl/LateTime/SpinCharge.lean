module

public import Mbl.LateTime.SectorSpreading
public import Mbl.Memory.Support
public import Mbl.Localization.Diagonalizer

/-!
# Particle number and local observables on spin chains

The only singleton number sectors are the empty and the full
configuration. At three or more sites no sector has dimension two.
A local change moves the particle number by at most the number of
sites on which the operator acts.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Memory.Ising Memory.ProductSystem Nonresonance Localization.Spin

variable {I : Type*} [Fintype I]

def particleCount (x : Bits I) : ℝ := ∑ i, if x i then 1 else 0

lemma particleCount_permute (x : Bits I) (p : Equiv.Perm I) :
    particleCount (x ∘ p) = particleCount x :=
  Equiv.sum_comp p (fun i => if x i then (1:ℝ) else 0)

private lemma constant_alone (x : Bits I) (h : ∀ i j, x i = x j) : Alone particleCount x := by
  intro y he
  funext i
  by_contra hn
  have hh (j) := h j i
  unfold particleCount at he
  cases ha : x i <;> cases hb : y i <;> try exact hn (ha.trans hb.symm)
  · exact (ne_of_lt (Finset.sum_lt_sum (s := univ)
      (f := fun j => if x j then (1:ℝ) else 0) (g := fun j => if y j then (1:ℝ) else 0)
      (fun j _ => by cases y j <;> simp [hh j,ha])
      ⟨i,mem_univ _,by simp [ha,hb]⟩)) he
  · exact (ne_of_gt (Finset.sum_lt_sum (s := univ)
      (f := fun j => if y j then (1:ℝ) else 0) (g := fun j => if x j then (1:ℝ) else 0)
      (fun j _ => by cases y j <;> simp [hh j,ha])
      ⟨i,mem_univ _,by simp [ha,hb]⟩)) he

lemma alone_constant {x : Bits I} (h : Alone particleCount x) (i j : I) : x i = x j := by
  classical
  simpa using congrFun (h _ (particleCount_permute x (Equiv.swap i j)).symm) i

theorem particleCount_third (hn : 3 ≤ Fintype.card I) (x y : Bits I)
    (he : particleCount x = particleCount y) (hne : x ≠ y) :
    ∃ z, particleCount x = particleCount z ∧ z ≠ x ∧ z ≠ y := by
  classical
  by_contra! hh
  apply hne
  refine constant_alone x (fun i j => ?_) y he
  by_contra hij
  have hs (a b : I) (hab : x a ≠ x b) : x ∘ Equiv.swap a b = y := by
    apply hh _ (particleCount_permute x _).symm
    intro hz
    exact hab (by simpa using (congrFun hz a).symm)
  have hc : ({i,j} : Finset I).card < (univ : Finset I).card := by
    rw [card_univ]
    have hu := card_insert_le i ({j} : Finset I)
    rw [card_singleton] at hu
    omega
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_insert, mem_singleton, not_or] at hk
  by_cases hkj : x k = x j
  · have hz := (hs i j hij).trans (hs i k (by rw [hkj]; exact hij)).symm
    have hji : j ≠ i := fun h => hij (congrArg x h).symm
    have hjk : j ≠ k := Ne.symm hk.2
    exact hij (by simpa [Equiv.swap_apply_of_ne_of_ne hji hjk] using congrFun hz j)
  · have hz := (hs i j hij).trans (hs k j hkj).symm
    have hij' : i ≠ j := fun h => hij (congrArg x h)
    have hik : i ≠ k := Ne.symm hk.1
    exact hij (by simpa [Equiv.swap_apply_of_ne_of_ne hik hij'] using (congrFun hz i).symm)

lemma particleCount_extremes {x y : Bits I} (hx : Alone particleCount x)
    (hy : Alone particleCount y) (hne : x ≠ y) :
    |particleCount x - particleCount y| = Fintype.card I := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  simp_rw [particleCount, fun j => alone_constant hx j i, fun j => alone_constant hy j i]
  cases ha : x i <;> cases hb : y i <;> try exact (hi (ha.trans hb.symm)).elim
  · simp
  · simp

theorem particleCount_change {S : Finset I} {x y : Bits I}
    (h : Outside (σ := fun _ : I => Bool) S x y) :
    |particleCount x - particleCount y| ≤ S.card := by
  let z := fun i => (if x i then (1:ℝ) else 0) - (if y i then 1 else 0)
  have hz : particleCount x - particleCount y = ∑ i ∈ S, z i := by
    rw [particleCount, particleCount, ← sum_sub_distrib]
    exact (sum_subset (subset_univ S) (f := z) fun i _ hi => by simp [z,h i hi]).symm
  rw [hz]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    Finset.sum_le_sum (s := S) (f := fun i => |z i|) (g := fun _ => (1:ℝ))
      (fun i _ => by unfold z; split_ifs <;> norm_num)

variable [DecidableEq I]

theorem totalNumber_diagonal : totalNumber I = realDiag (particleCount (I := I)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [totalNumber, bit, Matrix.sum_apply, particleCount, realDiag]
  simp [totalNumber, bit, Matrix.sum_apply, realDiag, diagonal_apply_ne _ h]

variable {U A : Operator I}

lemma preserves_count (hu : Commute (totalNumber I) U) {x y : Bits I} (h : U x y ≠ 0) :
    particleCount x = particleCount y := by
  have he := congrArg (fun M : Operator I => M x y) hu.eq
  simp only [totalNumber_diagonal, realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  exact Complex.ofReal_inj.mp (mul_right_cancel₀ h (he.trans (mul_comm _ _)))

theorem count_support {S : Finset I} (hu : Commute (totalNumber I) U)
    (ha : OnSites (σ := fun _ : I => Bool) S A) (i j : Bits I) (h : coords U A i j ≠ 0) :
    |particleCount i - particleCount j| ≤ S.card := by
  simp only [coords, Matrix.mul_apply, Matrix.star_apply] at h
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hx)
  have h₁ := preserves_count hu (star_ne_zero.mp (left_ne_zero_of_mul hy))
  have h₂ := preserves_count hu (right_ne_zero_of_mul hx)
  rw [← h₁, ← h₂]
  exact particleCount_change (ha.support y x (right_ne_zero_of_mul hy))

theorem exchange_spreading {E : Bits I → ℝ} {H B ρ : Operator I}
    (hn : 3 ≤ Fintype.card I)
    (hU : U ∈ unitary (Operator I)) (hE : coords U H = realDiag E)
    (hu : Commute (totalNumber I) U) (he : TraceRelations particleCount E)
    {S : Finset I} (hs : 2 * S.card < Fintype.card I)
    (hi : OnSites (σ := fun _ : I => Bool) S A)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    Concentrates (fun t => stateExpectation ρ (commutatorSquare H A B t))
      (2048 * Real.pi^2 * (ρ * ρ).trace.re) := by
  refine charge_spreading hU hE he (particleCount_third hn) particleCount
    (Nat.cast_nonneg S.card) ?_ (count_support hu hi) ha hb hρ ht
  intro i j h₁ h₂ hij
  rw [particleCount_extremes h₁ h₂ hij]
  exact_mod_cast hs

end Mbl.LateTime
