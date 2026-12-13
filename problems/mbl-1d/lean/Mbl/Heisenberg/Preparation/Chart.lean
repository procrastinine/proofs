module

public import Mbl.Heisenberg.Preparation.Density
public import Mbl.Heisenberg.Preparation.Secant
public import Mbl.Heisenberg.Collar.Charge
public import Mbl.Heisenberg.Collar.Measurable
public import Mbl.Heisenberg.Collar.Tensor

/-!
# Choosing a charge-preserving basis on a cell of the field mesh
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg zpow_mul

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {v x y : Sample}
    (P : CoreProblem u I M J) (h : Size u r J) {m : Mesh u r}

/-- One fixed reference basis per usable cell. -/
structure Chart (P : CoreProblem u I M J) (r : ℕ) (v : Sample) where
  center : Sample
  active : center ∈ P.active
  base : Frame (P.matrix center)
  regular : P.Regular r center v base
  conserve : Commute base.U (totalUp I)

lemma matrix_conserve (hx : x ∈ P.domain) : Commute (P.matrix x) (totalUp I) := by
  refine Commute.add_left ?_ (P.V_conserve x hx)
  obtain ⟨d,hd⟩ := Collar.total_diag I
  rw [hd]
  exact diag_commute _ _

lemma matrix_measurable : Measurable[localSpace field J] P.matrix := by
  let _ : MeasurableSpace Sample := localSpace field J
  refine Measurable.add ?_ P.V_meas
  refine Matrix.measurable_iff.mpr fun i j => ?_
  by_cases hij : i = j
  · subst j
    simp only [realDiag,diagonal_apply_eq]
    exact Complex.continuous_ofReal.measurable.comp ((local_energy_measurable I 1 i).mono
      (localSpace_mono P.left_subset) le_rfl)
  simp only [realDiag,diagonal_apply_ne _ hij]
  exact measurable_const

include h in
theorem chart_exists {l : Label J} (hl : P.Usable m v l) :
    ∃ C : P.Chart r v, label m J C.center = l := by
  obtain ⟨z,hz,rfl,f,hf⟩ := hl
  obtain ⟨p,hp⟩ := f.nonzero_diagonal
  have hr : P.Regular r z v (f.permute p) := by
    intro i j hij
    rw [Frame.permute_slope,Frame.permute_slope]
    exact hf _ _ (p.injective.ne hij)
  have he : Function.Injective (f.permute p).E := by
    intro i j he
    by_contra hn
    have hh := (hr i j hn).1
    rw [he,sub_self,abs_zero] at hh
    exact (h.zpos _).not_ge hh
  have hc := P.matrix_conserve (P.active_subset hz)
  have hs : Commute (f.permute p).U (totalUp I) := by
    obtain ⟨d,hd⟩ := Collar.total_diag I
    rw [hd] at hc ⊢
    exact (f.permute p).commute_of_diagonal hc he hp
  exact ⟨⟨z,hz,f.permute p,hr,hs⟩,rfl⟩

namespace Chart

variable {P} (C : P.Chart r v)

def Here (m : Mesh u r) (x : Sample) := x ∈ P.active ∧ m.same J x C.center

lemma here_center (m : Mesh u r) : C.Here m C.center :=
  ⟨C.active,fun _ _ => rfl⟩

lemma gaps : Collar.Gaps C.base.E (u^(-(corePower r:ℤ))) := by
  intro i a ha j hj
  rw [mem_singleton.mp ha]
  exact (C.regular _ _ (Ne.symm (mt mem_singleton.mpr hj))).1

def change (x : Sample) := coords C.base.U (P.matrix x - P.matrix C.center)

def basis (x : Sample) := C.base.U * Collar.columns C.base.E (C.change x)

def level (x : Sample) (i : Config I) := (coords (C.basis x) (P.matrix x) i i).re

lemma change_eq (x : Sample) :
    realDiag C.base.E + C.change x = coords C.base.U (P.matrix x) := by
  rw [change,coords_sub,C.base.diag,add_sub_cancel]

lemma change_adjoint (hx : x ∈ P.active) :
    IsSelfAdjoint (realDiag C.base.E + C.change x) := by
  rw [C.change_eq]
  exact (coords_hermitian _ (P.matrix_hermitian (P.active_subset hx))).isSelfAdjoint

lemma change_conserve (hx : x ∈ P.active) : Commute (C.change x) (totalUp I) := by
  have hc := C.conserve.star_star
  rw [Collar.total_star] at hc
  exact (hc.mul_left ((P.matrix_conserve (P.active_subset hx)).sub_left
    (P.matrix_conserve (P.active_subset C.active)))).mul_left C.conserve

lemma basis_measurable : Measurable[localSpace field J] C.basis := by
  let _ : MeasurableSpace Sample := localSpace field J
  have hm : Measurable C.change :=
    (measurable_const.mul (P.matrix_measurable.sub measurable_const)).mul measurable_const
  exact measurable_const.mul (Collar.measurable_columns measurable_const hm)

lemma level_measurable (i : Config I) :
    Measurable[localSpace field J] (fun x => C.level x i) := by
  let _ : MeasurableSpace Sample := localSpace field J
  have hm : Measurable (fun x => coords (C.basis x) (P.matrix x)) :=
    ((continuous_star.measurable.comp C.basis_measurable).mul P.matrix_measurable).mul
      C.basis_measurable
  exact Complex.continuous_re.measurable.comp (Matrix.measurable_iff.mp hm i i)

end Chart

end CoreProblem

end Rotation

end Mbl.Heisenberg
