import Kpz.ModeExclusion.GaugeTestEntries
import Kpz.Profile.ScatterGaugeExponential

/-!
# Replacing all spatial factors by a single translation phase

The error in any suffix is bounded by the sum of the errors in the
individual cells. The bound is only used at a fixed finite mesh, where
every cell can be made arbitrarily accurate.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Chain
open Scatter Cut

variable {d n j : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {α β : Type} [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {R K ε N s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]

variable (J : JointRows hS q Q κ)
  (a : Index α β j → Fin (d-1)) (l : Index α β j → RowLabel) (N : ℝ)

def gridCost (z : ℂ) (w : ℝ × Ω) :=
  ∑ i : Fin j, ‖J.listFactor a l N (block α β i) w - z‖

def edge (i : Fin j) (z : ℂ) := z^(j-i.val) - z^(j-(i.val+1))

def cellChord (i : Fin j) (w : ℝ × Ω) :=
  sheet J a l N i w - sheet J a l N (i.val+1) w

lemma edge_eq (i : Fin j) (z : ℂ) : edge i z = z^(j-(i.val+1)) * (z-1) := by
  rw [edge,show j-i.val=j-(i.val+1)+1 by omega,pow_succ]
  ring

lemma edge_norm (i : Fin j) {z : ℂ} (hz : ‖z‖ = 1) : ‖edge i z‖ = ‖z-1‖ := by
  rw [edge_eq,norm_mul,norm_pow,hz,one_pow,one_mul]

lemma sheet_error (k : ℕ) (w : ℝ × Ω) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖sheet J a l N k w - z^(j-k)‖ ≤ gridCost J a l N z w := by
  let e (i : Fin j) := ‖J.listFactor a l N (block α β i) w - z‖
  have he (v : List (Fin j)) : ‖J.listFactor a l N (region α β v) w - z^v.length‖ ≤
      (v.map e).sum := by
    induction v with
    | nil => simp [JointRows.listFactor,region]
    | cons i v ih =>
      have hp : region α β (i::v) = block α β i ++ region α β v := by simp [region]
      rw [hp,factor_split J a l N (List.Perm.refl _),List.length_cons,pow_succ',
        List.map_cons,List.sum_cons]
      refine (Abel.multiply_error (factor_norm _ _ _ _ _ _) ?_).trans (add_le_add le_rfl ih)
      rw [norm_pow,hz,one_pow]
  let v := (List.finRange j).drop k
  have hv : v.Nodup := (List.nodup_finRange _).drop
  have hh := he v
  rw [show v.length = j-k by simp [v],← List.sum_toFinset e hv] at hh
  exact hh.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => norm_nonneg _))

lemma chord_error (i : Fin j) (w : ℝ × Ω) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖cellChord J a l N i w - edge i z‖ ≤ 2 * gridCost J a l N z w := by
  rw [cellChord,edge,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (sheet_error J a l N i w hz)
    (sheet_error J a l N (i.val+1) w hz))

end Kpz.Profile.Gauge.Chain
