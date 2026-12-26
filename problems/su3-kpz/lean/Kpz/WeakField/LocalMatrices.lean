import Kpz.WeakField.Compact

/-!
# Joint continuity of the four local matrices

For an interaction in a fixed finite-dimensional subspace, the
energy and the successor depend linearly on its coefficients.
The spin depends linearly on the chosen Lie direction. The
physical current is a sum of commutators of these continuous
matrices.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

open Kpz.Yangian.Cells

variable {N d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open Kpz.ThermalTransport Kpz.Singlet
variable {ι : Type*} [TopologicalSpace ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E →ₗ[ℝ] Flows) (hw : ∀ z, width (F z) + 1 ≤ m)

omit [NeZero d] [NeZero m] in
lemma spin_continuous {p : ι → Fin N → ℝ} (hp : Continuous p) (a : Fin m) :
    Continuous (fun i => inside a (V.act (p i))) := by
  let P : (Fin N → ℝ) →ₗ[ℝ] One d :=
    ⟨⟨V.act,V.act_add⟩,fun x v => (V.act_smul x v).trans (Complex.coe_smul x _)⟩
  let L : One d →ₗ[ℂ] ChainOp d m := ⟨⟨loc a,loc_add a⟩,loc_smul a⟩
  exact (L.continuous_of_finiteDimensional.comp
    (P.continuous_of_finiteDimensional.comp hp)).matrix_reindex _ _

omit [NeZero d] in
lemma kron_continuous {X Y : ι → One d} (hx : Continuous X) (hy : Continuous Y) :
    Continuous (fun i => X i ⊗ₖ Y i) := by
  apply continuous_matrix
  intro a b
  exact (hx.matrix_elem a.1 b.1).mul (hy.matrix_elem a.2 b.2)

omit [NeZero d] [NeZero m] in
lemma flux_continuous {h : ι → Two d} {q : ι → Fin m → One d} (hh : Continuous h)
    (hq : ∀ a, Continuous (fun i => q i a)) :
    Continuous (fun i => cellFlux (h i) (q i)) := by
  unfold cellFlux
  apply continuous_finsetSum
  intro a _
  have hi : Continuous (fun i => (1 : One d) ⊗ₖ q i a) :=
    kron_continuous continuous_const (hq a)
  have ho : Continuous (fun i => q i a ⊗ₖ (1 : One d)) :=
    kron_continuous (hq a) continuous_const
  exact (((hh.mul hi).sub (hi.mul hh)).const_smul Complex.I |>.const_smul a.val).add
    (((hh.mul ho).sub (ho.mul hh)).const_smul (-Complex.I) |>.const_smul (m-a.val))

lemma family {z : ι → E} {b : ι → ℝ} {p : ι → Fin N → ℝ} (hz : Continuous z)
    (hb : Continuous b) (hp : Continuous p) :
    Family (fun i => experiment Q (hw (z i)) (p i) (b i)) := by
  have hh : Continuous (fun i => (Q.localTerm (Nat.le_of_succ_le (hw (z i)))).bond) := by
    simp only [Q.grouped_bond]
    exact ((Q.groupLinear m).comp F).continuous_of_finiteDimensional.comp hz
  refine ⟨hb,hh,?_,?_,?_⟩
  · have he (i) : (experiment Q (hw (z i)) (p i) (b i)).q =
        (∑ a : Fin m, inside a (V.act (p i))) ⊗ₖ (1 : One (d^m)) := Q.spin_probe (p i)
    simp only [he]
    exact kron_continuous (continuous_finsetSum _ fun a _ => spin_continuous hp a) continuous_const
  · change Continuous (fun i => (Q.localTerm ((width_shift _).trans (hw (z i)))).bond)
    simp only [Q.grouped_bond]
    exact ((Q.groupLinear m).comp (shift.comp F)).continuous_of_finiteDimensional.comp hz
  · change Continuous (fun i => (Q.currentTerm (hw (z i)) (p i)).bond)
    simp only [← Q.cell_current]
    exact flux_continuous hh fun a => spin_continuous hp a


end Kpz.WeakField
