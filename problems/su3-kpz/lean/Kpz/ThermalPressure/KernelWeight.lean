import Kpz.ThermalPressure.KernelSpectral
import Kpz.ThermalPressure.Tilt
import Kpz.ThermalPressure.GreenTilt
import Kpz.ThermalPressure.Rational
import Kpz.ThermalDefect.RectangleMean
import Kpz.ThermalDefect.SiteLaw

/-!
# The fusion weight is the weight of the vertical channel

The weight with which the pair of rows at the fusion point mixes its two
neighbouring products is the mixed weight of the fusion equation for the
centred partition ratios. The exponents of the two descriptions differ by
the means of the entering terms, and these are related by the source.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology ContDiff

namespace Kpz.ThermalPressure.Kernel

section Trivial
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {c : Flows}

lemma entrance_trivial (R : SpectralRow Q) (h : R.U = fun _ => 1) (hc : width c ≤ m) (w : ℂ) :
    entrance Q m R.U c w = 0 := by
  have he : ThermalDefect.field R.U w = scalarInput R.Aux d (fun _ => 0) := by
    funext x
    simp [h,ThermalDefect.field,displaced,ThermalDefect.tangent,scalarInput]
  rw [entrance,he,scalar_response _ Q contDiff_const hc]
  simp [shiftMean]

lemma ratio_trivial (R : SpectralRow Q) (h : R.U = fun _ => 1) (hc : width c + 1 ≤ m) (w : ℂ) :
    ratio R hc w = 1 := by
  rw [ratio,entrance_trivial R h (Nat.le_of_succ_le hc)]
  refine tendsto_nhds_unique (single_limit _ 1 (0 : Term R.Aux (d^m))) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  rw [ThermalDefect.single,map_zero,value,add_zero]
  exact (div_self (partition_ne_zero _ _ (free_herm _))).symm

end Trivial

section Physical
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots
variable {k d N m : ℕ} [NeZero k] [NeZero d] [NeZero m] {G : LieAlg N}
  {V : LaxFamily.Rep G (Fin d)} {Q : RationalSquare V} {c : Flows} {site : RowIndex k}
  {D : PhysicalFamily Q site} {T : AtomTable}

/-- The mean of the entering term of a row. -/
def rowMean (D : PhysicalFamily Q site) (m : ℕ) [NeZero m] (c : Flows) (a s : ℕ) (u : ℝ) : ℂ :=
  ntr (entrance Q m (D.row a s).U c u)

/-- The centred partition ratio of a row. -/
def centredRatio (D : PhysicalFamily Q site) (hc : width c + 1 ≤ m) (a s : ℕ) (u : ℝ) : ℂ :=
  Complex.exp (rowMean D m c a s u) * ratio (D.row a s) hc u

lemma centredRatio_trivial {a s : ℕ} (h : a = 0 ∨ k ≤ a ∨ s = 0) (hc : width c + 1 ≤ m)
    (u : ℝ) : centredRatio D hc a s u = 1 := by
  rw [centredRatio,rowMean,entrance_trivial _ (D.trivial a s h) (Nat.le_of_succ_le hc),
    ratio_trivial _ (D.trivial a s h),ntr_zero,Complex.exp_zero,one_mul]

lemma ratios_value (hc : width c + 1 ≤ m) (j : RowIndex k) (u : ℝ) :
    ratios (still hc) D.rows 0 j u = centredRatio D hc (j.1.val+1) (j.2+1) u := by
  change (((D.rows j).curve (still hc)).row 0 u).z
    (affineBond (Q.cellEnergy (still hc).base) (Q.cellEnergy (still hc).direction) 0) = _
  rw [still_value]
  exact ratio_centred (D.rows j) hc u

lemma product_mean (hc : width c ≤ m) (A B : SpectralRow Q) (u : ℝ) :
    ntr (ThermalDefect.response Q m (PhysicalFamily.productBeam A B u).F c) =
      ntr (entrance Q m A.U c u) + ntr (entrance Q m B.U c u) := by
  have h := B.gate.complex_product (A.realBeam u).smooth hc (real_inside u)
  change ntr (ThermalDefect.response Q m (fun t => incoming ((A.realBeam u).F t)
    (displaced B.U u t) (ThermalDefect.field B.U u t)) c) = _
  rw [h]
  exact incoming_mean (block_unit m (B.gate.unit _ (real_inside u))) _ _

lemma horizontal_mean (hc : width c ≤ m) (i : RowIndex k) (u : ℝ) :
    ntr (ThermalDefect.response Q m (D.horizontalBeam i u).F c) =
      rowMean D m c (i.1.val+1) (i.2+2) u + rowMean D m c (i.1.val+1) i.2 u :=
  product_mean hc _ _ u

lemma vertical_mean (hc : width c ≤ m) (i : RowIndex k) (u : ℝ) :
    ntr (ThermalDefect.response Q m (D.verticalBeam i u).F c) =
      rowMean D m c (i.1.val+2) (i.2+1) u + rowMean D m c i.1.val (i.2+1) u +
        edgeShift site c i u := by
  set M := PhysicalFamily.productBeam (D.row (i.1.val+2) (i.2+1)) (D.row i.1.val (i.2+1)) u
  have ha := Slots.offset_smooth (site.1.val+1) (site.2+1) i.1.val i.2 u
  have h := (response_add (ι:=M.Aux) Q m c M.smooth (scalar_smooth M.Aux d ha)).trans
    (congrArg _ (scalar_response M.Aux Q ha hc))
  change ntr (ThermalDefect.response Q m (fun t => M.F t + scalarInput M.Aux d
    (Slots.offset (site.1.val+1) (site.2+1) i.1.val i.2 u) t) c) = _
  rw [h,ntr_add,ntr_smul,ntr_one,mul_one,product_mean hc]
  rfl


lemma ratio_real_pos (hc : width c + 1 ≤ m) (a s : ℕ) (u : ℝ) :
    0 < (ratio (D.row a s) hc u).re ∧ (ratio (D.row a s) hc u).im = 0 :=
  limit_pos _ 1 (input_herm _ m hc u)

lemma ratio_ne' (hc : width c + 1 ≤ m) (a s : ℕ) (u : ℝ) : ratio (D.row a s) hc u ≠ 0 := by
  intro h
  have := (ratio_real_pos (D:=D) hc a s u).1
  rw [h,Complex.zero_re] at this
  exact lt_irrefl 0 this

lemma centredRatio_ne (hc : width c + 1 ≤ m) (a s : ℕ) (u : ℝ) : centredRatio D hc a s u ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (ratio_ne' hc a s u)

lemma vertical_ratios (hc : width c + 1 ≤ m) (i : RowIndex k) (u : ℝ) :
    ∏ j ∈ Fusion.V i, ratios (still hc) D.rows 0 j u =
      centredRatio D hc i.1.val (i.2+1) u * centredRatio D hc (i.1.val+2) (i.2+1) u := by
  rw [prod_vertical]
  have hi := i.1.isLt
  congr 1
  · by_cases h : 1 ≤ i.1.val
    · rw [dite_eq_left h,ratios_value]
      congr 1; simp; omega
    · rw [dite_eq_right h,centredRatio_trivial (Or.inl (by omega))]
  · by_cases h : i.1.val + 2 < k
    · rw [dite_eq_left h,ratios_value]
    · rw [dite_eq_right h,centredRatio_trivial (Or.inr (Or.inl (by omega)))]

lemma horizontal_ratios (hc : width c + 1 ≤ m) (i : RowIndex k) (u : ℝ) :
    ∏ j ∈ Fusion.H i, ratios (still hc) D.rows 0 j u =
      centredRatio D hc (i.1.val+1) (i.2+2) u * centredRatio D hc (i.1.val+1) i.2 u := by
  rw [prod_horizontal,ratios_value]
  congr 1
  by_cases h : 1 ≤ i.2
  · rw [ite_eq_left h,ratios_value]
    congr 1; omega
  · rw [ite_eq_right h,centredRatio_trivial (Or.inr (Or.inr (by omega)))]

lemma mix_formula {p e x y : ℂ} (hy : y ≠ 0) (hs : p * e * x + (1 - p) * y ≠ 0) :
    p + (1 - p) * (p * (e * x / y - 1)) * (1 + p * (e * x / y - 1))⁻¹ =
      p * e * x / (p * e * x + (1 - p) * y) := by
  have h₁ : 1 + p * (e * x / y - 1) = (p * e * x + (1 - p) * y) / y := by
    field_simp; ring
  rw [h₁,inv_div]
  field_simp
  ring

/-- The mixed weight of the tilted fusion equation is the weight of the vertical channel at the
fusion point. -/
theorem fusion_weight_eq (hT : D.spectrum T) (hc : width c + 1 ≤ m) (i : RowIndex k) (u : ℝ) :
    mixedWeight (tiltJet (ratios (still hc) D.rows) (siteSource site T (fun _ _ => 0)) c c 0 0)
      i u = fusionWeight D hc i u := by
  have hc' := Nat.le_of_succ_le hc
  have hZ (j : RowIndex k) : ratios (still hc) D.rows 0 j u ≠ 0 := by
    rw [ratios_value]; exact centredRatio_ne hc _ _ u
  have hF : tiltJet (ratios (still hc) D.rows) (siteSource site T (fun _ _ => 0)) c c 0 0 i u =
      (∑ j ∈ Fusion.V i, Complex.log (ratios (still hc) D.rows 0 j u)) -
      (∑ j ∈ Fusion.H i, Complex.log (ratios (still hc) D.rows 0 j u)) +
      (Fusion.source (siteSource site T (fun _ _ => 0)) c i u : ℂ) := by
    simp only [tiltJet,charge,affineJet,jets]
    rw [zero_smul,add_zero]
    simp only [Pi.add_apply,Pi.sub_apply,ver,hor,Matrix.cons_val_zero]
    rw [rational_axis hT.sourceModel c i u]
  have hflow := (hT.source i u).flow Q hc'
  rw [horizontal_mean hc',vertical_mean hc'] at hflow
  have h₁ := ratio_ne' (D:=D) hc (i.1.val+1) (i.2+2) u
  have h₂ := ratio_ne' (D:=D) hc (i.1.val+1) i.2 u
  have hE : Complex.exp (tiltJet (ratios (still hc) D.rows) (siteSource site T (fun _ _ => 0))
      c c 0 0 i u) = Complex.exp (-edgeShift site c i u) *
      (ratio (D.row (i.1.val+2) (i.2+1)) hc u * ratio (D.row i.1.val (i.2+1)) hc u) /
      (ratio (D.row (i.1.val+1) (i.2+2)) hc u * ratio (D.row (i.1.val+1) i.2) hc u) := by
    rw [hF,Complex.exp_add,Complex.exp_sub,Complex.exp_sum,Complex.exp_sum,
      Finset.prod_congr rfl (fun j _ => Complex.exp_log (hZ j)),
      Finset.prod_congr rfl (fun j _ => Complex.exp_log (hZ j)),vertical_ratios,
      horizontal_ratios,← hflow]
    simp only [centredRatio,Complex.exp_sub,Complex.exp_add,Complex.exp_neg]
    have e₁ := Complex.exp_ne_zero (rowMean D m c (i.1.val+1) (i.2+2) u)
    have e₂ := Complex.exp_ne_zero (rowMean D m c (i.1.val+1) i.2 u)
    have e₃ := Complex.exp_ne_zero (rowMean D m c (i.1.val+2) (i.2+1) u)
    have e₄ := Complex.exp_ne_zero (rowMean D m c i.1.val (i.2+1) u)
    have e₅ := Complex.exp_ne_zero (edgeShift site c i u)
    field_simp
  have hm := mass_ne (D:=D) (hc:=hc) i u
  unfold mixedWeight rate increment expm priorWeight
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.inv_apply,Pi.one_apply]
  rw [hE,fusionWeight]
  unfold verticalMass horizontalMass at hm ⊢
  have hy := mul_ne_zero h₁ h₂
  have hs : (Fusion.base i : ℂ) * Complex.exp (-edgeShift site c i u) *
      (ratio (D.row (i.1.val+2) (i.2+1)) hc u * ratio (D.row i.1.val (i.2+1)) hc u) +
      (1 - (Fusion.base i : ℂ)) *
        (ratio (D.row (i.1.val+1) (i.2+2)) hc u * ratio (D.row (i.1.val+1) i.2) hc u) ≠ 0 := by
    intro h; apply hm; rw [← h]; ring
  rw [mix_formula hy hs]
  ring


/-- The weight of the vertical channel in the test of the fusion equation is the fusion weight
times the full weight. -/
lemma vertical_weight (hT : D.spectrum T) (hc : width c + 1 ≤ m) (W : Fusion.Family k) (r : ℕ)
    (i : RowIndex k) (u : ℝ) :
    (RowSum.v (mixedWeight (tiltJet (ratios (still hc) D.rows) (siteSource site T (fun _ _ => 0))
      c c 0 0)) W r i u : ℂ) = fusionWeight D hc i u * RowSum.g W r i u := by
  obtain ⟨a,ha,hae⟩ := vertical_positive D hc i u
  obtain ⟨b,hb,hbe⟩ := horizontal_positive D hc i u
  have hq : fusionWeight D hc i u = ((a/(a+b) : ℝ) : ℂ) := by
    rw [fusionWeight,hae,hbe]; push_cast; rfl
  unfold RowSum.v RowSum.g ThermalState.Fusion.realPart
  rw [Pi.mul_apply,Pi.mul_apply,fusion_weight_eq hT hc i u,hq,Complex.re_ofReal_mul]
  push_cast
  ring

end Physical

end Kpz.ThermalPressure.Kernel
