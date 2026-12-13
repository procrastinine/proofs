module

public import Mbl.LateTime.CosetAverage
public import Mbl.LateTime.Spreading

/-!
# Concentration across sectors

There is no restriction on the second observable or on the number
of one-dimensional sectors. A support condition on the first
observable ensures that its squared commutator has the same phase
average on every coset.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory UnitAddTorus Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Nonresonance

variable {ι κ : Type*} [Fintype ι] {s : ι → κ} {p : Equiv.Perm ι}
    {A : Matrix ι ι ℂ}

namespace SameHaarMean

private lemma flip {f g : UnitAddTorus ι → ℂ}
    (h : SameHaarMean p (fun x => star (f x) * g x)) :
    SameHaarMean p (fun x => star (g x) * f x) := by
  simpa only [star_mul, star_star] using! h.adjoint

private lemma commute_right {g : UnitAddTorus ι → ℂ} {X : UnitAddTorus ι → Matrix ι ι ℂ}
    (h : ∀ i j, SameHaarMean p (fun x => g x * X x i j)) (B : Matrix ι ι ℂ) (i j : ι) :
    SameHaarMean p (fun x => g x * commutator (X x) B i j) := by
  simp_rw [commutator, Matrix.sub_apply, Matrix.mul_apply, mul_sub, Finset.mul_sum]
  refine SameHaarMean.sub (SameHaarMean.sum _ fun k => ?_) (SameHaarMean.sum _ fun k => ?_)
  · simpa only [mul_assoc] using! (h i k).mul_const (B k j)
  · simpa only [mul_left_comm (B i k)] using! (h k j).const_mul (B i k)

variable [DecidableEq ι]

theorem measurement (hc : ∀ c : ι → ℤ, (∀ i, c (p i) = c i) →
      ∀ i j, s i = s j → c i = c j)
    (hs : ∀ i j, s i = s j → i ≠ j → ∃ k, s i = s k ∧ k ≠ i ∧ k ≠ j)
    (ha : SeparatedSingletons s A) (ρ B : Matrix ι ι ℂ) :
    SameHaarMean p (fun x => (ρ * speedSq (phaseConjugate A x) B).trace) := by
  let C := fun x => commutator (phaseConjugate A x) B
  have h₁ (i j k l : ι) : SameHaarMean p (fun x => star (phaseConjugate A x i j) * C x k l) :=
    commute_right (X := phaseConjugate A) (g := fun x => star (phaseConjugate A x i j))
      (two_entries hc hs ha i j) B k l
  have h₂ (i j k l : ι) : SameHaarMean p (fun x => star (C x i j) * C x k l) :=
    commute_right (X := phaseConjugate A) (g := fun x => star (C x i j))
      (fun a b => flip (h₁ a b i j)) B k l
  have h₃ (i j : ι) : SameHaarMean p (fun x => speedSq (phaseConjugate A x) B i j) := by
    simp_rw [speedSq, Matrix.mul_apply, Matrix.star_apply]
    exact SameHaarMean.sum _ fun k => h₂ k i k j
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact SameHaarMean.sum _ fun i => SameHaarMean.sum _ fun j => (h₃ j i).const_mul (ρ i j)

end SameHaarMean

variable [DecidableEq ι] {E : ι → ℝ} {ρ B H U : Matrix ι ι ℂ}

theorem sector_spreading (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (he : TraceRelations s E)
    (hs : ∀ i j, s i = s j → i ≠ j → ∃ k, s i = s k ∧ k ≠ i ∧ k ≠ j)
    (hi : SeparatedSingletons s (coords U A))
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hρ : 0 < frobeniusNorm ρ ^ 2) :
    Concentrates (fun t => stateExpectation ρ (commutatorSquare H A B t))
      (2048 * Real.pi^2 * frobeniusNorm ρ ^ 2) := by
  obtain ⟨p,hp,hc⟩ := sector_cycle s
  have hh := SameHaarMean.measurement hc hs hi (coords U ρ) (coords U B)
  exact coset_spreading hU hE he hp ha hb hρ hh.real

theorem charge_spreading (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (he : TraceRelations s E)
    (hs : ∀ i j, s i = s j → i ≠ j → ∃ k, s i = s k ∧ k ≠ i ∧ k ≠ j)
    (q : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hsep : ∀ i k, Alone s i → Alone s k → i ≠ k → 2*L < |q i - q k|)
    (hi : ∀ i j, coords U A i j ≠ 0 → |q i - q j| ≤ L)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    Concentrates (fun t => stateExpectation ρ (commutatorSquare H A B t))
      (2048 * Real.pi^2 * (ρ * ρ).trace.re) := by
  have hh := sector_spreading hU hE he hs (SeparatedSingletons.of_charge q hL hsep hi)
    ha hb (purity_pos ht)
  rwa [frobenius_trace, hρ.star_eq] at hh

end Mbl.LateTime
