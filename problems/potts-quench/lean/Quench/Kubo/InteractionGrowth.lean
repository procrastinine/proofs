module

public import Quench.Kubo.LightCone

/-!
# Propagation by commutators of bounded interactions
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo.Locality

open Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  {X Y D M : Matrix I I ℂ} {A B : ℝ}

local notation "Op" => Matrix I I ℂ


/-- An observable remains approximately insensitive to a distant term
if each commutator with the generator is a sum over a bounded number of
nearer terms. The predicates `P j` can include any possible cut bonds. -/
theorem propagation {J : Type*} {P : ℕ → Op → Prop} {d : ℕ} {q : ℝ}
    (hX : X.IsHermitian) (hq : 0 ≤ q) (g : J → Op)
    (size : ∀ j M, P j M → ‖M‖ ≤ q)
    (start : ∀ j M, P (j+1) M → ⁅M,D⁆ = 0)
    (step : ∀ j M, P (j+1) M → P j M ∧ ∃ s : Finset J,
      s.card ≤ d ∧ (∀ i ∈ s, P j (g i)) ∧ ⁅M,X⁆ = -∑ i ∈ s, ⁅M,g i⁆)
    (j : ℕ) {M : Op} (hM : P j M) (t : ℝ) :
    ‖⁅M,evolve X D t⁆‖ ≤
      2*q*‖D‖*(1/2:ℝ)^j * Real.exp (8*d*q*|t|) := by
  induction j generalizing M t with
  | zero =>
    rw [pow_zero,mul_one]
    refine (lie_norm M _).trans ?_
    rw [evolve_norm hX]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (size _ _ hM) zero_le_two) (norm_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))
  | succ j ih =>
    have hz := start _ _ hM
    obtain ⟨hM',s,hs,hg,he⟩ := step _ _ hM
    refine commutator_bound hX (M := M) (D := D) (A := 2*q*‖D‖*(1/2:ℝ)^(j+1))
      (B := 8*d*q) (by rw [hz,norm_zero]; positivity) ?_ t
    intro u
    let b := 2*q*‖D‖*(1/2:ℝ)^j * Real.exp (8*d*q*|u|)
    have hb : 0 ≤ b := by unfold b; positivity
    rw [he,neg_lie,norm_neg,sum_lie]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _i ∈ s, 4*q*b) (sum_le_sum fun i hi => ?_) ?_
    · exact double_norm (size _ _ hM') (size _ _ (hg _ hi)) (ih hM' u) (ih (hg _ hi) u)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans_eq ?_
    unfold b
    rw [pow_succ]
    ring

omit [Nonempty I] in
theorem commute_iff (X Y : Op) : ⁅X,Y⁆ = 0 ↔ Commute X Y := by
  rw [Ring.lie_def,sub_eq_zero]
  rfl

omit [Nonempty I] in
/-- Retain exactly the terms meeting the observable. The condition
allows the generating Hamiltonian to have an arbitrary scalar shift. -/
theorem restrict_sum {J : Type*} [Fintype J] (g : J → Op) (s : Finset J)
    (hX : ∃ t : ℝ, X = t • (1 : Op) - ∑ i, g i)
    (h : ∀ i, i ∉ s → Commute M (g i)) :
    ⁅M,X⁆ = -∑ i ∈ s, ⁅M,g i⁆ := by
  obtain ⟨t,rfl⟩ := hX
  have hz : ⁅M,t • (1 : Op)⁆ = 0 := (commute_iff _ _).2 ((Commute.one_right M).smul_right t)
  rw [lie_sub,hz,zero_sub,lie_sum]
  exact congrArg Neg.neg (sum_subset (subset_univ s) fun i _ hi => (commute_iff _ _).2 (h i hi)).symm

end Quench.Potts.Kubo.Locality
end
