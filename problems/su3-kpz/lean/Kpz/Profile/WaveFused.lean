import Kpz.Profile.WaveAngleLag
import Kpz.Profile.ScatterEndpointRows

/-!
# The spectral multiplier of the fused row

Fictitious rows on the boundary have multiplier one. With this
convention the horizontal and vertical products give a single formula
at all heights and widths, including the fundamental rectangle.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


lemma Diagonal.product {D : ChargeSpectrum Q κ} {T U : Hs d →L[ℂ] Hs d}
    {F G : ℝ × Ω → ℂ} (h : Diagonal D T F) (g : Diagonal D U G) :
    Diagonal D (T*U) (fun p => F p * G p) :=
  (g.compose h).congr (.of_forall fun _ => mul_comm _ _)

lemma Diagonal.linear_combination {D : ChargeSpectrum Q κ} {T U : Hs d →L[ℂ] Hs d}
    {F G : ℝ × Ω → ℂ} (h : Diagonal D T F) (g : Diagonal D U G) (a b : ℂ) :
    Diagonal D (a • T + b • U) (fun p => a * F p + b * G p) := by
  refine ⟨fun _ hv => D.space.add_mem (D.space.smul_mem a (h.stable _ hv))
    (D.space.smul_mem b (g.stable _ hv)),?_⟩
  intro v
  let x : D.space := ⟨T v.val,h.stable _ v.2⟩
  let y : D.space := ⟨U v.val,g.stable _ v.2⟩
  have hs := Lp.coeFn_add (a • D.transform x) (b • D.transform y)
  have ht := Lp.coeFn_smul a (D.transform x)
  have hu := Lp.coeFn_smul b (D.transform y)
  filter_upwards [hs,ht,hu,h.action v,g.action v] with p hp hpt hpu hv hw
  change D.transform (a • x + b • y) p = _
  change D.transform x p = _ at hv
  change D.transform y p = _ at hw
  rw [map_add,map_smul,map_smul,hp,Pi.add_apply,hpt,hpu,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,hv,hw]
  ring

namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)

def extended (p : ℝ × Ω) (a s : ℕ) (u : ℝ) : ℂ :=
  if h : 1 ≤ a ∧ a < d ∧ 1 ≤ s then
    A.F p (⟨a-1,by omega⟩,s-1) u
  else 1

lemma extended_index (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) :
    A.extended p (i.1.val+1) (i.2+1) u = A.F p i u := by
  rw [extended,dite_eq_left ⟨Nat.succ_pos _,row_height_lt i,Nat.succ_pos _⟩]
  rfl

lemma extended_boundary (p : ℝ × Ω) {a s : ℕ} (hb : a = 0 ∨ d ≤ a ∨ s = 0) (u : ℝ) :
    A.extended p a s u = 1 := by
  rw [extended,dite_eq_right (by omega)]

lemma extended_diagonal (a s : ℕ) (u : ℝ) :
    Diagonal J.spectrum (realRow S hS a s u) (fun p => A.extended p a s u) := by
  by_cases h : 1 ≤ a ∧ a < d ∧ 1 ≤ s
  · simp only [realRow,extended,dite_eq_left h]
    exact (J.diagonal _ _).congr ((A.agree _ _).mono fun _ h' => h'.symm)
  · simp only [realRow,extended,dite_eq_right h]
    exact Diagonal.id J.spectrum

lemma extended_unit (p : ℝ × Ω) (a s : ℕ) (u : ℝ) :
    ‖A.extended p a s u‖ = 1 := by
  rw [extended]
  split
  · exact A.unit _ _ _
  · exact norm_one

def fused (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) : ℂ :=
  let a := i.1.val+1
  let s := i.2+1
  let r := (verticalWeight d a s : ℂ)
  (1-r) * (A.extended p a (s-1) u * A.extended p a (s+1) u) +
    r * (A.extended p (a-1) s u * A.extended p (a+1) s u)

theorem fusion_diagonal (i : RowIndex d) (u : ℝ) :
    Diagonal J.spectrum (pairedRows i u 1 (by simp)) (fun p => A.fused p i u) := by
  rw [paired_fusion S hS]
  exact ((A.extended_diagonal _ _ _).product (A.extended_diagonal _ _ _)).linear_combination
    ((A.extended_diagonal _ _ _).product (A.extended_diagonal _ _ _)) _ _

theorem fused_charge (i : RowIndex d) (u : ℝ) :
    pairedRows i u 1 (by simp) (qv Q 0) ∈ J.spectrum.space ∧
      ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient (pairedRows i u 1 (by simp) (qv Q 0)) p =
        A.fused p i u := by
  have hd := A.fusion_diagonal i u
  have hm := hd.stable _ J.spectrum.charge
  refine ⟨hm,?_⟩
  rw [J.spectrum.coefficient_of_mem hm]
  exact hd.charge_value

lemma fused_bound (p : ℝ × Ω) (i : RowIndex d) (u : ℝ) : ‖A.fused p i u‖ ≤ 1 := by
  let r := verticalWeight d (i.1.val+1) (i.2+1)
  have hr : 0 < r := verticalWeight_gt (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _)
  have hr' : r < 1 := verticalWeight_lt (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _)
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,A.extended_unit,mul_one]
  change ‖1-(r:ℂ)‖ + ‖(r:ℂ)‖ ≤ 1
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hr'.le),Real.norm_of_nonneg hr.le]
  linarith

lemma measurable_row_composition (i : RowIndex d) {g : ℝ → ℂ} (hg : Measurable g) :
    Measurable (fun r : ℝ × (ℝ × Ω) => A.F r.2 i (g r.1)) :=
  A.measurable.comp (measurable_snd.prodMk (measurable_const.prodMk (hg.comp measurable_fst)))

lemma measurable_extended (a s : ℕ) :
    Measurable (fun r : ℝ × (ℝ × Ω) => A.extended r.2 a s r.1) := by
  by_cases h : 1 ≤ a ∧ a < d ∧ 1 ≤ s
  · simp only [extended,dite_eq_left h]
    exact A.measurable_row_composition _ Complex.continuous_ofReal.measurable
  · simp only [extended,dite_eq_right h]
    exact measurable_const

lemma measurable_fused (i : RowIndex d) :
    Measurable (fun r : ℝ × (ℝ × Ω) => A.fused r.2 i r.1) :=
  (measurable_const.mul ((A.measurable_extended _ _).mul (A.measurable_extended _ _))).add
    (measurable_const.mul ((A.measurable_extended _ _).mul (A.measurable_extended _ _)))

lemma measurable_pairPhase (i : RowIndex d) (t : ℝ) :
    Measurable (fun r : ℝ × (ℝ × Ω) => A.pairPhase r.2 i r.1 t) := by
  have h : Continuous (fun u => upperPoint u t) := by unfold upperPoint; fun_prop
  exact (A.measurable_row_composition i h.measurable).mul
    (A.measurable_row_composition i (continuous_star.comp h).measurable)

end Continuation
end JointRows
end Kpz.Profile.Cut
