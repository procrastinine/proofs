module

public import Quench.Kubo.Pairs
public import Quench.Kubo.Laplace

/-!
# Finite positive response measures at every compatible momentum

Each ordered pair of levels contributes its time-averaged Boltzmann
weight at the signed frequency β(Eᵢ−Eⱼ)/(2π). The construction retains
zero-frequency atoms and permits arbitrary degeneracies.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)

open Real MeasureTheory

variable (S : RowSpectrum C n)

def frequency (β : ℝ) (i j : X) := β * shift S i j / (2*π)

variable [NeZero n]

def weight (β p : ℝ) (f : C → ℝ) (i j : X) :=
  prefactor S β p f i j * mass (β * shift S i j)

theorem weight_nonneg (β p : ℝ) (f : C → ℝ) (i j : X) :
    0 ≤ weight S β p f i j :=
  mul_nonneg (prefactor_nonneg S _ _ _ _ _) (mass_nonneg _)

def atomic (β p : ℝ) (f : C → ℝ) : FiniteMeasure ℝ :=
  let μ : X × X → Measure ℝ := fun ij =>
    ENNReal.ofReal (weight S β p f ij.1 ij.2) • Measure.dirac (frequency S β ij.1 ij.2)
  let _ : ∀ ij, IsFiniteMeasure (μ ij) := fun ij =>
    (Measure.dirac (frequency S β ij.1 ij.2)).smul_finite ENNReal.ofReal_ne_top
  ⟨Measure.sum μ,inferInstance⟩

theorem atomic_integral (β p : ℝ) (f : C → ℝ) (g : ℝ → ℝ) :
    (∫ E, g E ∂(atomic S β p f : Measure ℝ)) =
      ∑ i, ∑ j, weight S β p f i j * g (frequency S β i j) := by
  let μ : X × X → Measure ℝ := fun ij =>
    ENNReal.ofReal (weight S β p f ij.1 ij.2) • Measure.dirac (frequency S β ij.1 ij.2)
  have hi : Integrable g (Measure.sum μ) :=
    integrable_sum_measure
      (fun _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
      (hasSum_fintype _).summable
  change (∫ E, g E ∂Measure.sum μ) = _
  rw [integral_sum_measure hi,tsum_fintype,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show μ (i,j) = ENNReal.ofReal (weight S β p f i j) • Measure.dirac (frequency S β i j)
    from rfl,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (weight_nonneg S _ _ _ _ _)]
  rfl

def basis (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) :=
  (RowSpectrum.exists_orthonormal C n (Equiv.refl C)).choose

omit [NeZero n] in
theorem basis_orthonormal (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) :
    (basis C n).Orthonormal :=
  (RowSpectrum.exists_orthonormal C n (Equiv.refl C)).choose_spec.1

/-- The value at size zero is a convention to allow arbitrary sequences. -/
def spectrum (β p : ℝ) (f : C → ℝ) (n : ℕ) : FiniteMeasure ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    atomic (basis C n) β p f

theorem spectrum_eq (β p : ℝ) (f : C → ℝ) :
    spectrum β p f n = atomic (basis C n) β p f := by
  rw [spectrum,dite_eq_right (NeZero.ne n)]

end Quench.Potts.Kubo
end
