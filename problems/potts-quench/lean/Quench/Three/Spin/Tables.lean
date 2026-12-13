module

public import Quench.Three.Spin.Ceiling
public import Quench.Three.Spin.Heights

/-!
# Spin mass in joint energy and momentum windows

For a finite circumference we keep the entire block of the spin
matrix between each pair of windows. Its squared Hilbert–Schmidt
norm is independent of the bases chosen in the two windows. Bounds
on a union of windows prepare the passage to the spectral measure.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus FK Spectral RowSpectrum Modular

variable {f : Colour → ℝ} {n : ℕ} [NeZero n] {u A K H T : ℝ}

def table (S : RowSpectrum Colour n) (f : Colour → ℝ) (A : ℝ) : Weights :=
  fun p => (∑ i ∈ Modular.window S p.1, ∑ j ∈ Modular.window S p.2, ‖S.spin f i j‖^2) / A

variable (S : RowSpectrum Colour n)

theorem table_nonneg (f : Colour → ℝ) (hA : 0 < A) (p : Label × Label) :
    0 ≤ table S f A p := by unfold table; positivity

theorem table_symmetric (f : Colour → ℝ) (A : ℝ) (a b : Label) :
    table S f A (a,b) = table S f A (b,a) := by
  unfold table
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [spin,spin,S.entry_swap,norm_star]

theorem window_below (a : Label) (ha : energy a ≤ H) :
    Modular.window S a ⊆ S.below ell (H+1) := by
  intro i hi
  have h := (abs_le.mp ((Modular.mem_window S a i).mp hi).1).2
  have hb := (ground_interval (ringVacuum Colour n) normalization (NeZero.pos n)).1
  unfold scaled at h
  rw [mem_below,conformalEnergy,RowLine.gap_eq _ _ normalization,
    div_le_iff₀ (by positivity)]
  rw [energy,div_le_iff₀ (by positivity)] at ha
  linarith [pi_gt_three]

theorem windows_below (s : Finset Label) (hs : ∀ a ∈ s, energy a ≤ H) :
    s.biUnion (Modular.window S) ⊆ S.below ell (H+1) := by
  intro i hi
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp hi
  exact window_below S a (hs a ha) h

theorem table_union (s t : Finset Label) :
    (∑ a ∈ s, ∑ b ∈ t, table S f A (a,b)) =
      (∑ i ∈ s.biUnion (Modular.window S), ∑ j ∈ t.biUnion (Modular.window S), ‖S.spin f i j‖^2) / A := by
  rw [sum_biUnion (disjoint_windows S (s:Set Label))]
  simp_rw [sum_biUnion (disjoint_windows S (t:Set Label)), Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp [table,Finset.sum_div]

theorem table_column (hA : 0 < A) (s t : Finset Label)
    (hs : ∀ a ∈ s, energy a ≤ K) (ht : ∀ b ∈ t, energy b ≤ H) :
    (∑ a ∈ s, ∑ b ∈ t, table S f A (a,b)) ≤ S.column f ell (K+1) (H+1) / A := by
  rw [table_union]
  refine div_le_div_of_nonneg_right ?_ hA.le
  refine (sum_le_sum fun i _ =>
    sum_le_sum_of_subset_of_nonneg (windows_below S t ht)
      (fun j _ _ => sq_nonneg ‖S.spin f i j‖)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (windows_below S s hs) (fun i _ _ => by positivity)

def blockBound (T u K H : ℝ) := T * exp (T+(K+1)) * (1+(H+1))^u

theorem table_bound (hA : 0 < A) (hT : 0 < T) (hu : 0 ≤ u)
    (hH : 0 ≤ H)
    (h : S.MatrixBound f ell (K+1) (H+1) u (T * exp (T/1 + 1*(K+1)) * A))
    (s t : Finset Label) (hs : ∀ a ∈ s, energy a ≤ K) (ht : ∀ b ∈ t, energy b ≤ H) :
    (∑ a ∈ s, ∑ b ∈ t, table S f A (a,b)) ≤ blockBound T u K H := by
  refine (table_column S hA s t hs ht).trans ((div_le_iff₀ hA).mpr (h.1.trans ?_))
  rw [div_one,one_mul,mul_right_comm _ A,blockBound]
  have hp : 0 ≤ min (H+1) (n:ℝ) := by positivity
  gcongr
  exact min_le_left _ _

end Quench.Potts.Three.Magnetic
