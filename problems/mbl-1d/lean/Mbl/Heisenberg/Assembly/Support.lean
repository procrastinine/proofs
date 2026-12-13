module

public import Mbl.Heisenberg.Assembly.Measurable

/-!
# Support and symmetries of the preliminary interactions

Diagonal controls allow neighboring cores to overlap on their middle spins.
The two gates incident to a cut only spread its residual term over the two
cores and the next middle on either side.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}

lemma controlled_realDiag {I M Λ : Finset ℤ} (hd : Disjoint I M) (h : I ∪ M ⊆ Λ)
    (f : Config M → Config I → ℝ) :
    controlled hd h (fun z => realDiag (f z)) =
      realDiag (fun s => f (restrictConfig (subset_union_right.trans h) s)
        (restrictConfig (subset_union_left.trans h) s)) := by
  ext s t
  rw [controlled_apply]
  by_cases he : s = t
  · subst t
    simp [realDiag]
  rw [realDiag,realDiag,diagonal_apply_ne _ he]
  split
  next ha =>
    apply diagonal_apply_ne
    intro hi
    refine he (funext fun j => ?_)
    by_cases hj : j.val ∈ I
    · exact congrFun hi ⟨j,hj⟩
    · exact ha j hj
  · rfl

lemma diag_add {Λ : Finset ℤ} (f g : Config Λ → ℝ) :
    realDiag (fun s => f s + g s) = realDiag f + realDiag g := by
  ext s t
  by_cases h : s = t <;> simp [realDiag,h]

lemma middleEnergy_eq (k : ℤ) (hk : k ∈ b.cells) (j : Fin w.t) (ω : Sample) :
    realDiag (w.middleEnergy k hk j ω) =
      embed (w.middle_volume k hk j) (realDiag (energy (w.middle k j) 1 ω)) := by
  rw [realDiag,realDiag,embed_diagonal]
  rfl

lemma commute_adjoint {Λ : Finset ℤ} {A X : Op Λ} (ha : A ∈ unitary (Op Λ))
    (hx : Commute A X) : Commute (star A) X := by
  calc
    star A * X = star A * (X*A) * star A := by
      rw [mul_assoc, mul_assoc,ha.2, mul_one]
    _ = X * star A := by rw [← hx.eq,← mul_assoc,ha.1,one_mul]

namespace System

variable (D : w.System u mesh) (σ : w.Choice) (k : ℤ) (hk : k ∈ b.cells) (ω : Sample)

lemma gate_unit : D.gate σ k ω ∈ unitary (Op b.volume) := by
  rw [gate]
  split
  next h => exact controlled_unitary _ _ _ (fun z => (D.sol k h _ _ z).unit ω)
  next => exact one_mem _

lemma gate_total : Commute (D.gate σ k ω) (totalUp b.volume) := by
  rw [gate]
  split
  next h => exact controlled_total _ _ _ (fun z => (D.sol k h _ _ z).conserve ω)
  next => exact Commute.one_left _

lemma gate_support (l : ℤ) (hl : k ≤ l) (hl' : l ≤ k+1) :
    Supported (b.around k R) (D.gate σ l ω) := by
  rw [gate]
  split
  next h =>
    exact (controlled_supported _ _ _).mono
      ((w.subset_fields l _ _).trans (fields_near h hl hl' _ _))
  next => exact Supported.one _

lemma remainder_support : Supported (b.span k k) (D.remainder σ k ω) := by
  rw [remainder]
  split
  next h => exact (embed_supported _ _).mono (w.cut_strip k h.1 _)
  next => exact Supported.zero _

include hk

lemma E_support : Supported (b.around k R) (realDiag (D.E σ k ω)) := by
  unfold E
  simp only [dite_eq_left hk]
  rw [diag_add,middleEnergy_eq]
  have hsub := fields_near (w := w) hk le_rfl (by omega) (σ (k-1)) (σ k)
  refine Supported.add ?_ ((embed_supported _ _).mono
    ((w.middle_controls k (σ (k-1)) (σ k)).trans ((w.controls_fields k _ _).trans hsub)))
  rw [show realDiag (D.coreEnergy k hk (σ (k-1)) (σ k) ω) =
        controlled (w.disjoint k (σ (k-1)) (σ k)) (w.support_volume k hk _ _)
          (fun z => realDiag ((D.sol k hk _ _ z).E ω)) from
      (controlled_realDiag _ _ (fun z => (D.sol k hk _ _ z).E ω)).symm]
  exact (controlled_supported _ _ _).mono ((w.subset_fields k _ _).trans hsub)

omit hk
lemma P_support (_hk : k ∈ b.cells) (ω : Sample) : Supported (b.around k R) (D.P σ k ω) := by
  have hs := (D.gate_support σ k ω k le_rfl (by omega)).mul
    (D.gate_support σ k ω (k+1) (by omega) le_rfl)
  exact (hs.star.mul ((D.remainder_support σ k ω).mono (cell_around (by omega) (by omega)))).mul hs

lemma P_selfAdjoint (_hk : k ∈ b.cells) (ω : Sample) : IsSelfAdjoint (D.P σ k ω) := by
  have hx : IsSelfAdjoint (D.remainder σ k ω) := by
    rw [remainder]
    split
    · exact ((D.red k (σ k)).F.adjoint ω).map _
    · exact IsSelfAdjoint.zero _
  unfold IsSelfAdjoint at hx
  unfold IsSelfAdjoint P coords
  simp only [star_mul,hx,star_star,mul_assoc]

lemma P_commute (_hk : k ∈ b.cells) (ω : Sample) : Commute (D.P σ k ω) b.total := by
  rw [b.total_eq]
  have hx : Commute (D.remainder σ k ω) (totalUp b.volume) := by
    rw [remainder]
    split
    · exact embed_total _ ((D.red k (σ k)).F.conserve ω)
    · exact Commute.zero_left _
  have hg := (D.gate_total σ k ω).mul_left (D.gate_total σ (k+1) ω)
  have hu := mul_mem (D.gate_unit σ k ω) (D.gate_unit σ (k+1) ω)
  exact ((commute_adjoint hu hg).mul_left hx).mul_left hg

end System

end Mbl.Heisenberg.Rotation.Windows
