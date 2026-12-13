module

public import Monitored.Gates
public import Monitored.Routing

/-!
# Analytic rank witnesses and fixed terminal indices

The Hilbert spaces of the two terminals can include pinned wires.
Inserting their basis labels pads the transfer matrix with zeroes.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Set

namespace Monitored

variable {A I J K L X Y : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

def EntireMatrix (f : A → Matrix I J ℂ) : Prop :=
  ∀ i j, AnalyticOnNhd ℂ (fun x => f x i j) univ

namespace EntireMatrix

theorem const (M : Matrix I J ℂ) : EntireMatrix (fun _ : A => M) :=
  fun _ _ => analyticOnNhd_const

theorem linear [FiniteDimensional ℂ A] (L : A →ₗ[ℂ] Matrix I J ℂ) :
    EntireMatrix (fun x => L x) := by
  intro i j x _
  exact ((Matrix.entryLinearMap ℂ ℂ i j).comp L).toContinuousLinearMap.analyticAt x

theorem submatrix {f : A → Matrix I J ℂ} (hf : EntireMatrix f) (r : K → I) (c : L → J) :
    EntireMatrix (fun x => (f x).submatrix r c) :=
  fun i j => hf (r i) (c j)

theorem mul [Fintype J] {f : A → Matrix I J ℂ} {g : A → Matrix J K ℂ}
    (hf : EntireMatrix f) (hg : EntireMatrix g) :
    EntireMatrix (fun x => f x * g x) := by
  intro i j x hx
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hf i k x hx).fun_mul (hg k j x hx)

theorem det [Fintype I] [DecidableEq I] {f : A → Matrix I I ℂ} (hf : EntireMatrix f) :
    AnalyticOnNhd ℂ (fun x => (f x).det) univ := by
  intro x hx
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul ?_
  exact Finset.analyticAt_fun_prod _ fun i _ => hf (σ i) i x hx

end EntireMatrix

variable [Fintype I] [Fintype J] [DecidableEq X] [DecidableEq Y]
  (r : I ↪ Y) (c : J ↪ X)

def pad (M : Matrix I J ℂ) : Matrix Y X ℂ :=
  ((1 : Matrix Y Y ℂ).submatrix id r) * M * ((1 : Matrix X X ℂ).submatrix c id)

@[simp]
theorem pad_at (M : Matrix I J ℂ) (i : I) (j : J) :
    pad r c M (r i) (c j) = M i j := by
  classical
  simp [pad, Matrix.mul_apply, Matrix.one_apply, r.injective.eq_iff, c.injective.eq_iff,
    ite_mul, mul_ite]

theorem rank_pad [Fintype X] (M : Matrix I J ℂ) : (pad r c M).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h : M = (pad r c M).submatrix r c := by ext; simp
    have hh := Matrix.rank_submatrix_le (pad r c M) r c
    rw [← h] at hh
    exact hh

theorem EntireMatrix.pad {f : A → Matrix I J ℂ} (hf : EntireMatrix f) :
    EntireMatrix (fun x => pad r c (f x)) :=
  ((EntireMatrix.const _).mul hf).mul (EntireMatrix.const _)

end Monitored
