import Kpz.YangianBoundary.Interaction
import Kpz.YangianEnergy.ChangeBasis
import Kpz.ThermalCells.Rotation

/-!
# Relabelling spectral words

The Taylor coefficients of a row commute with a change of physical
labels. When the product state of the magnetic field is preserved,
the normalized pressure is unchanged as well.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L M : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)
    (f : Fin L ↪ Fin M) {p : Fin L}

def rename (a : Letter p) : Letter (f p) := ⟨f a.site,f.injective.ne a.fresh,a.shift⟩

lemma rename_nodes (l : Word p) : nodes (l.map (rename f)) = (nodes l).map f := by
  simp only [nodes,List.map_map]
  rfl

lemma rename_shifts (l : Word p) :
    (l.map (rename f)).map Letter.shift = l.map Letter.shift := by
  rw [List.map_map]
  rfl

variable (F : ChainOp d L →⋆ₐ[ℂ] ChainOp d M)
    (hf : ∀ i A, F (loc i A) = loc (f i) A)

include hf

lemma rename_pair {i j : Fin L} (h : i ≠ j) (A : Two d) :
    F (pair h A) = pair (f.injective.ne h) A := by
  rw [sum_two A]
  simp only [map_sum, map_smul, pair_kron, map_mul, hf]

lemma rename_row (l : Word p) (u : ℝ) :
    row Q (l.map (rename f)) u = F (row Q l u) := by
  induction l with
  | nil => rw [List.map_nil,row_nil,row_nil,map_one]
  | cons a l ih =>
    rw [List.map_cons,row_cons,row_cons,map_mul,ih,gate,gate,rename_pair f F hf]
    rfl

lemma rename_log (l : Word p) (u : ℝ) :
    logarithm Q (l.map (rename f)) u = F (logarithm Q l u) := by
  have h := iterated_linear (F.toAlgHom.toLinearMap.restrictScalars ℝ) (smooth_row Q l) 1 u
  rw [iteratedDeriv_one,iteratedDeriv_one] at h
  have e : row Q (l.map (rename f)) = fun t => F (row Q l t) := funext (rename_row Q f F hf l)
  rw [logarithm,logarithm,e,map_mul]
  exact congrArg₂ (· * ·) h (map_star F _).symm

lemma rename_order (l : Word p) (n : ℕ) :
    order Q (l.map (rename f)) n = F (order Q l n) := by
  have h := iterated_linear (F.toAlgHom.toLinearMap.restrictScalars ℝ) (smooth_log Q l) n 0
  have e : logarithm Q (l.map (rename f)) = fun t => F (logarithm Q l t) :=
    funext (rename_log Q f F hf l)
  rw [order,order,e,map_smul]
  exact congrArg (Complex.I • ·) h

lemma rename_interaction (l : Word p) (x : Flows) :
    interaction Q (l.map (rename f)) x = F (interaction Q l x) := by
  rw [interaction_sum,interaction_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rename_order Q f F hf,← Complex.coe_smul,← Complex.coe_smul,map_smul]

omit hf in
lemma log_partition [NeZero d] {X : Obs d L} (h : Xᴴ = X) :
    Real.log (partition X 1).re = Real.log ‖partition X 1‖ := by
  have e : (((partition X 1).re : ℝ) : ℂ) = partition X 1 :=
    Complex.ext rfl (partition_im _ 1 h).symm
  exact congrArg Real.log ((congrArg (fun z : ℂ => ‖z‖) e).symm.trans
    (by rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos (partition_pos _ 1 h)])).symm

variable [NeZero d]

omit hf in
lemma system_gibbs (l : Word p) (x : Flows) :
    (system Q v μ l).value x =
      Real.log ‖gibbs (field v μ V L) 1 (weight (interaction Q l x) 1)‖ := by
  have ha := field_herm v μ V L
  have hb := interaction_star Q l x
  have hh : (field v μ V L + interaction Q l x)ᴴ = field v μ V L + interaction Q l x :=
    by rw [conjTranspose_add, ha, hb]
  have hc : Commute (field v μ V L) (interaction Q l x) :=
    (interaction_spin Q l x v).symm.smul_left _
  rw [system_value,log_partition hh,log_partition ha,
    ← Real.log_div (norm_ne_zero_iff.mpr (partition_ne_zero _ 1 hh))
      (norm_ne_zero_iff.mpr (partition_ne_zero _ 1 ha)),
    gibbs,norm_div,partition,weight_split hc]

lemma system_rename
    (hg : ∀ X, gibbs (field v μ V M) 1 (F X) = gibbs (field v μ V L) 1 X)
    (l : Word p) (x : Flows) :
    (system Q v μ (l.map (rename f))).value x = (system Q v μ l).value x := by
  have h := NormedSpace.map_exp F.toAlgHom
    F.toAlgHom.toLinearMap.continuous_of_finiteDimensional (-(interaction Q l x))
  change F (NormedSpace.exp _) = NormedSpace.exp (F _) at h
  rw [map_neg] at h
  rw [system_gibbs,system_gibbs,rename_interaction Q f F hf,weight,weight,
    one_smul,one_smul,← h,hg]

end Kpz.Yangian.BoundaryRow
