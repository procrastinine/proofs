import Kpz.WeakField.LocalMatrices

/-!
# Weak fields for all unit directions

Fix a nontrivial physical representation. Compactness of the
Euclidean unit sphere and a compact set of nonzero flows and
inverse temperatures allow a common field interval, lower bound
and initial time.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

def directions (N : ℕ) := {v : Fin N → ℝ | ∑ a, (v a)^2 = 1}

theorem directions_compact (N : ℕ) : IsCompact (directions N) := by
  have hc : IsClosed (directions N) :=
    isClosed_eq (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2) continuous_const
  refine (isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset hc ?_
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
  have ha : (v a)^2 ≤ 1 := (Finset.single_le_sum (f:=fun j => (v j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ a)).trans_eq hv
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

open Kpz.Yangian.Cells

variable {N d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open Kpz.ThermalTransport Kpz.Singlet
variable {ι : Type*} [TopologicalSpace ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E →ₗ[ℝ] Flows) (hw : ∀ z, width (F z) + 1 ≤ m)

omit [NeZero d] in
theorem nonzero (hV : 0 < V.cT) (hv : v ∈ directions N) : V.act v ≠ 0 := by
  refine V.act_ne_zero hV v ?_
  rintro rfl
  simp [directions] at hv

theorem all_directions (hV : 0 < V.cT) {S : Set (E × ℝ)}
    (hs : IsCompact S) (hne : ∀ z ∈ S, F z.1 ≠ 0) :
    ∃ δ k T : ℝ, 0 < δ ∧ 0 < k ∧ 0 < T ∧
      ∀ z ∈ S, ∀ v (hv : v ∈ directions N), ∀ μ : ℝ, |μ| ≤ δ →
        let A := physical Q (hw z.1) v z.2 μ (nonzero v hV hv)
        k*μ^2 ≤ (A.spectrum.symm.I 0).real {0} ∧
        ∀ t : ℝ, T ≤ t → k*(t+μ^2*t^2) ≤ A.correlation.moment 2 t := by
  let := isCompact_iff_compactSpace.mp hs
  let := isCompact_iff_compactSpace.mp (directions_compact N)
  let I := S × directions N
  let z : I → E := fun i => i.1.val.1
  let b : I → ℝ := fun i => i.1.val.2
  let p : I → Fin N → ℝ := fun i => i.2.val
  have hh : Family (fun i => experiment Q (hw (z i)) (p i) (b i)) :=
    family Q F hw (continuous_subtype_val.comp continuous_fst).fst
      (continuous_subtype_val.comp continuous_fst).snd (continuous_subtype_val.comp continuous_snd)
  obtain ⟨δ,k,T,hδ,hk,hT,h⟩ := compact Q (fun i => hw (z i)) p
    (fun i => nonzero (p i) hV i.2.property) (fun i => hne i.1.val i.1.property) hh
  exact ⟨δ,k,T,hδ,hk,hT,fun u hu v hv => h (⟨u,hu⟩,⟨v,hv⟩)⟩


end Kpz.WeakField
