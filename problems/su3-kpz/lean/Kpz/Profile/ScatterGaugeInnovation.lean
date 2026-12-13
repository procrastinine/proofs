import Kpz.Profile.ScatterGaugeCasimir
import Kpz.Profile.ScatterMomentSelect
import Kpz.Profile.WaveIncrementGram

/-!
# Innovations at their natural amplitude

A row innovation is supported on words ending at the origin. Its
projection onto the charge at that site is exactly the row variance
times the charge. Removing the projection defines a centred vector
in the same translation fibre.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.LaxFamily
open Kpz.Fibre Kpz.Setting
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n d a s : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
  {q : Matrix (Fin d) (Fin d) ℂ}

def fluctuation (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) :=
  ((rowVariance d a s : ℂ)⁻¹) • vector R S hS ha₁ ha q u - qv q 0

lemma anchored (x : Hs d) (hl : x ∈ HL (Set.Iic 0)) (h : EL (Set.Iic (-1)) x = 0) :
    x ∈ Kf d := by
  refine mem_Kf_of hl (fun w hw he => ?_)
  have hx : SuppIn (Set.Iic (-1)) w := by
    intro i hi
    have hi' : i ≤ 0 := (show SuppIn (Set.Iic 0) w from by
      by_contra h₀;exact hw (hl _ h₀)) hi
    have hne : i ≠ 0 := fun e => (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hi)) (e ▸ he)
    simp only [Set.mem_Iic];omega
  apply hw
  rw [← cproj_apply_pos x hx]
  exact congrArg (fun y : Hs d => y w) h

lemma qv_anchored (ht : trace q = 0) : qv q 0 ∈ Kf d := by
  refine mem_Kf_of (HL_mono ((Iv_subset_Iic 0 1).trans
    (Set.Iic_subset_Iic.2 (by norm_num))) (qv_mem 0)) (fun w hw => ?_)
  exact Finsupp.mem_support_iff.mp (by rw [qv_support ht hw];simp)

include hs in
lemma innovation_anchored (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) :
    vector R S hS ha₁ ha q u ∈ Kf d := by
  have hc := charge R S hS ha₁ ha hh ht u
  have hn := spectralW_ne (width_ge_one ha₁ hs) (strip_real u)
  apply anchored _ (innovation_left _ (left R S hS ha₁ ha q u))
  rw [innovation,cut,← bn_translate,map_sub,map_smul,map_smul,charge_projection hc,
    EL_of_mem (Gate.bn_mem _ _),smul_smul,mul_sub,mul_one,mul_div_cancel₀ _ hn,sub_self]

include hs in
theorem fluctuation_anchored (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) :
    fluctuation hS R ha₁ ha q u ∈ Kf d :=
  Submodule.sub_mem _ (Submodule.smul_mem _
    _ (innovation_anchored hS R ha₁ ha hs hh ht u)) (qv_anchored ht)

include hs in
lemma innovation_site (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) :
    ⟪qv q 0,vector R S hS ha₁ ha q u⟫_ℂ = (chi q:ℂ)*(rowVariance d a s:ℂ) := by
  have hc := charge R S hS ha₁ ha hh ht u
  have hn := spectralW_ne (width_ge_one ha₁ hs) (strip_real u)
  rw [vector,innovation,cut,inner_sub_right,inner_smul_right,inner_smul_right,←bn_translate,
    charge_current_overlap hc hh ht,charge_previous_overlap hc ht,mul_zero,sub_zero,
    sub_sub_cancel,←mul_assoc,mul_div_cancel₀ _ hn,one_mul,←Complex.ofReal_mul,
    ←action_norm R ha S.two_le hh ht,normalizedHS_sq,R.action_herm hh]
  exact trace_of_hermitian_pair (R.action_herm hh) (R.action_herm hh)

include hs in
lemma fluctuation_site (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) :
    ⟪qv q 0,fluctuation hS R ha₁ ha q u⟫_ℂ = 0 := by
  have hγ := Complex.ofReal_ne_zero.mpr (rowVariance_pos S.two_le ha₁ ha hs).ne'
  rw [fluctuation,inner_sub_right,inner_smul_right,innovation_site hS R ha₁ ha hs hh ht,
    inner_qv_qv_self hh,mul_comm (chi q:ℂ),inv_mul_cancel_left₀ hγ,sub_self]

lemma spectral_real (a s : ℕ) (u : ℝ) :
    spectralW (halfWidth a s) u = (rowDenom a s u:ℂ) := by
  simp only [spectralW,rowDenom,Complex.ofReal_add,Complex.ofReal_pow]

include hs in
lemma innovation_size (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) :
    ‖vector R S hS ha₁ ha q u‖^2 = (2*rowDenom a s u - 1)*(chi q*rowVariance d a s) := by
  have hp : Predicted (rowDenom a s u) (cut R S hS ha₁ ha q u) := by
    refine ⟨rowDenom_ge ha₁ hs _,left _ _ _ _ _ _ _,?_⟩
    rw [←spectral_real]
    exact predict R S hS ha₁ ha hs hh ht u
  rw [vector,spectral_real,hp.variance,cut_norm S hS R ha₁ ha hh ht,
    action_norm R ha S.two_le hh ht,two_mul]

end Kpz.Profile.Cut.Contact
