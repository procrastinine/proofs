import Kpz.ThermalDefect.Row
import Kpz.ThermalDefect.PartitionTrace

/-!
# Fusion from a finite-dimensional diagram

When a product splits into two traces with known coefficients,
only the difference of two scalar traces is needed as a source.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d : ℕ} [NeZero d] {η : Bond d} {J : Type}
    {P : J → Row d} {s t : Finset J} {X Y : Row d} {p b : ℝ}

def diagram (η : Bond d) (P : J → Row d) (s t : Finset J)
    (X Y : Row d) (p b : ℝ) : Prop :=
  ∃ U H V : Row d, Nonempty (Joins η X Y U) ∧ Stack η P s H ∧ Stack η P t V ∧
    PartitionTrace U.input V.input H.input p ∧ ntr H.input - ntr V.input = b

theorem fusion (h : diagram η P s t X Y p b) :
    X.z η * Y.z η =
      ((1-p) * Real.exp (-p*b) : ℝ) * (∏ j ∈ s, (P j).z η) +
      (p * Real.exp ((1-p)*b) : ℝ) * (∏ j ∈ t, (P j).z η) := by
  obtain ⟨U,H,V,⟨h⟩,hh,hv,he,hb⟩ := h
  rw [← h.product,← hh.product,← hv.product]
  exact he.centred_limit hb η

lemma pos_product (h : ∀ j, (P j).inputᴴ = (P j).input) (η : Bond d) (s : Finset J) :
    Positive (∏ j ∈ s, (P j).z η) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact ⟨1,one_pos,by simp⟩
  | @insert j s hj ih =>
    rw [prod_insert hj]
    exact (Row.pos η (h j)).mul ih

theorem fusion_nonzero (h : diagram η P s t X Y p b)
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hr : ∀ j, (P j).inputᴴ = (P j).input) :
    X.z η ≠ 0 ∧ Y.z η ≠ 0 := by
  have he : Positive (X.z η * Y.z η) := by
    rw [fusion h]
    exact (Positive.mul ⟨_,mul_pos (sub_pos.mpr hp.2) (Real.exp_pos _),rfl⟩
      (pos_product hr _ _)).add (Positive.mul ⟨_,mul_pos hp.1 (Real.exp_pos _),rfl⟩
        (pos_product hr _ _))
  exact mul_ne_zero_iff.mp he.ne

/-- Off the boundary it is enough for the pair to be similar to a
Hermitian perturbation, with no bound on the conditioning of that basis. -/
def hermitianPair (η : Bond d) (X Y : Row d) : Prop :=
  ∃ W : Row d, Nonempty (Joins η X Y W) ∧ W.inputᴴ = W.input

lemma pair_nonzero (h : hermitianPair η X Y) : X.z η ≠ 0 ∧ Y.z η ≠ 0 := by
  obtain ⟨W,⟨h⟩,hw⟩ := h
  have hn := (Row.pos η hw).ne
  rw [h.product] at hn
  exact mul_ne_zero_iff.mp hn

end Kpz.ThermalDefect
