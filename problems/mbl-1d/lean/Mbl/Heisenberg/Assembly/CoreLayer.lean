module

public import Mbl.Heisenberg.Assembly.Support
public import Mbl.Heisenberg.Assembly.Fields
public import Mbl.Heisenberg.Assembly.Layer

/-!
# Simultaneous diagonalization of the cores

Each active core is diagonalized in every sector of its controls.
The product of these gates fixes the longitudinal fields on the middle
spins. Only the two gates at the ends of a cut can change its error.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows.System

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}
  (D : w.System u mesh)

open Collar

lemma controlled_diag {I M Λ : Finset ℤ} (hd : Disjoint I M) (h : I ∪ M ⊆ Λ)
    (V X : Config M → Op I) (e : Config M → Config I → ℝ)
    (he : ∀ z, coords (V z) (X z) = realDiag (e z)) :
    coords (controlled hd h V) (controlled hd h X) =
      realDiag (fun s => e (restrictConfig (subset_union_right.trans h) s)
        (restrictConfig (subset_union_left.trans h) s)) := by
  have hp : star V * X * V = fun z => realDiag (e z) := funext he
  rw [coords,← map_star,← map_mul,← map_mul,hp,controlled_realDiag]

lemma diag_sum {Λ : Finset ℤ} (S : Finset ℤ) (f : ℤ → Config Λ → ℝ) :
    realDiag (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, realDiag (f i) := by
  ext s t
  by_cases he : s = t <;> simp [Matrix.sum_apply,realDiag,he,Complex.ofReal_sum]

variable (σ : w.Choice) (ω : Sample)

def coreTerm (k : ℤ) : Op b.volume :=
  if hk : k ∈ b.cells then w.coreMatrix u D.hu D.hB D.red k hk (σ (k-1)) (σ k) ω else 0

def after : Op b.volume :=
  ∑ k ∈ b.cells, (D.coreTerm σ ω k + longitudinal b.volume ω (w.middle k (σ k)) +
    D.remainder σ k ω)

lemma gate_support_core (k : ℤ) (hk : k ∈ b.cells) :
    Supported (w.support σ k) (D.gate σ k ω) := by
  rw [gate,dite_eq_left hk,localGate]
  exact controlled_supported _ _ _

lemma gate_pair {k l : ℤ} (hk : k ∈ b.cells) (hl : l ∈ b.cells) (h : k ≠ l) :
    Commute (D.gate σ k ω) (D.gate σ l ω) := by
  rw [gate,gate,dite_eq_left hk,dite_eq_left hl,localGate,localGate]
  exact controlled_commute _ _ _ _ _ _ (w.cross σ hk hl h) (w.cross σ hl hk h.symm)

def coreLayer : Layer b.cells b.volume where
  op k := D.gate σ k ω
  unit k _ := D.gate_unit σ k ω
  total k _ := D.gate_total σ k ω
  pair _ hk _ hl h := D.gate_pair σ ω hk hl h

lemma gate_off {k l : ℤ} (hk : k ∈ b.cells) (hl : l ∈ b.cells) (h : k ≠ l) :
    Commute (D.gate σ k ω) (D.coreTerm σ ω l) := by
  rw [gate,coreTerm,dite_eq_left hk,dite_eq_left hl,localGate,← w.reconstruct]
  exact controlled_commute _ _ _ _ _ _ (w.cross σ hk hl h) (w.cross σ hl hk h.symm)

lemma core_diag (k : ℤ) (hk : k ∈ b.cells) (hg : D.good σ k ω) :
    coords (D.coreLayer σ ω).product (D.coreTerm σ ω k) =
      realDiag (D.coreEnergy k hk (σ (k-1)) (σ k) ω) := by
  rw [(D.coreLayer σ ω).single hk (fun _ hl hne => D.gate_off σ ω hl hk hne)]
  change coords (D.gate σ k ω) _ = _
  rw [gate,coreTerm,dite_eq_left hk,dite_eq_left hk,localGate,← w.reconstruct]
  refine controlled_diag _ _ _ _ (fun z => (D.sol k hk (σ (k-1)) (σ k) z).E ω) fun z =>
    (D.sol k hk (σ (k-1)) (σ k) z).diag ω ?_ ((hg hk).2 z)
  rw [w.problem_active]
  exact (hg hk).1

lemma middle_fix (k : ℤ) (hk : k ∈ b.cells) :
    coords (D.coreLayer σ ω).product (longitudinal b.volume ω (w.middle k (σ k))) =
      longitudinal b.volume ω (w.middle k (σ k)) := by
  apply Layer.fixed
  intro l hl
  change Commute (D.gate σ l ω) _
  rw [gate,dite_eq_left hl,localGate]
  exact longitudinal_commute _ (fun _ hz =>
    controlled_Z _ _ _ (disjoint_right.mp (w.middle_disjoint σ hl hk) hz))

lemma remainder_transform (k : ℤ) (hk : k ∈ b.cells) :
    coords (D.coreLayer σ ω).product (D.remainder σ k ω) = D.P σ k ω := by
  by_cases he : k < b.n
  · have hk' : k+1 ∈ b.cells := b.mem_cells.mpr ⟨by have := b.mem_cells.mp hk; omega,by omega⟩
    apply (D.coreLayer σ ω).double hk hk' (by omega)
    intro l hl h h'
    exact (D.gate_support_core σ ω _ hl).commute (D.remainder_support σ k ω)
      (w.far_cut σ hl h h')
  · have hz : D.remainder σ k ω = 0 := by
      rw [remainder,dite_eq_right (fun h => he h.2)]
    simp [P,hz,coords]

theorem after_transform (hg : ∀ k ∈ b.cells, D.good σ k ω) :
    coords (D.coreLayer σ ω).product (D.after σ ω) =
      realDiag (D.diagonal σ ω) + ∑ k ∈ b.cells, D.P σ k ω := by
  unfold System.diagonal
  rw [after,coords_sum,diag_sum,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [coords_add,coords_add,D.core_diag σ ω k hk (hg k hk),D.middle_fix σ ω k hk,
    D.remainder_transform σ ω k hk]
  unfold E
  simp only [dite_eq_left hk]
  rw [diag_add,middleEnergy_eq,embed_energy]

end Mbl.Heisenberg.Rotation.Windows.System
