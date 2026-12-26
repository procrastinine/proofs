import Kpz.Profile.WaveSutherland
import Kpz.Transport.CutIdentity
import Kpz.Profile.LimitProjection

/-!
# Moving a time derivative between two cut charges

A translated difference of cuts is a finite sum of charge increments.
Its derivative follows from the continuity equation, and unitarity makes
the derivative skew in the two arguments. Translation mixing then removes
the far ends of both sums.
-/

noncomputable section
open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
  Kpz.Setting Kpz.Fibre Kpz.Transport
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical

variable {d : ℕ} [NeZero d] {v w j y : Hs d} {η : Bond d}

lemma mixed_shift_zero (hv : v ∈ H0) (hw : w ∈ H0) :
    Tendsto (fun L : ℕ => ⟪v,Sh (L:ℤ) w⟫_ℂ) atTop (𝓝 0) := by
  have h₁ := ((tendsto_inner_Sh (H0.add_mem hv hw)).sub (tendsto_inner_Sh hv)).sub
    (tendsto_inner_Sh hw)
  have h₂ := ((tendsto_inner_Sh (H0.add_mem hv (H0.smul_mem Complex.I hw))).sub
    (tendsto_inner_Sh hv)).sub (tendsto_inner_Sh (H0.smul_mem Complex.I hw))
  have h := (h₁.sub (h₂.const_mul Complex.I)).div_const 2
  simp only [sub_zero,mul_zero,zero_div] at h
  refine h.congr fun L => ?_
  simp only [map_add,map_smul,inner_add_right,inner_add_left,inner_smul_left,inner_smul_right,
    Complex.conj_I]
  linear_combination - (⟪v,Sh (L:ℤ) w⟫_ℂ - ⟪w,Sh (L:ℤ) v⟫_ℂ) / 2 * Complex.I_sq

lemma mixed_difference_limit (hv : v ∈ H0) (hw : w ∈ H0) :
    Tendsto (fun L : ℕ => ⟪v-Sh (L:ℤ) v,w-Sh (L:ℤ) w⟫_ℂ) atTop (𝓝 (2*⟪v,w⟫_ℂ)) := by
  have h := (mixed_shift_zero hv hw).add (mixed_shift_zero hw hv).star
  have h' := h.const_sub (2*⟪v,w⟫_ℂ)
  rw [star_zero,add_zero,sub_zero] at h'
  refine h'.congr fun L => ?_
  rw [inner_sub_left,inner_sub_right,inner_sub_right,(Sh (L:ℤ)).inner_map_map,
    Complex.star_def,inner_conj_symm]
  ring

/-- A derivative identity for every finite interval ending at the cut. -/
structure CutDerivative (η : Bond d) (v j : Hs d) : Prop where
  left : v ∈ H0
  right : j ∈ H0
  derivative : ∀ L : ℕ, HasDerivAt (fun t => η.U t (v-Sh (L:ℤ) v)) (j-Sh (L:ℤ) j) 0

lemma CutDerivative.shift (hv : CutDerivative η v j) (m : ℤ) :
    CutDerivative η (Sh m v) (Sh m j) := by
  refine ⟨Kpz.Fibre.Sh_mem_H0 m hv.left,Kpz.Fibre.Sh_mem_H0 m hv.right,fun L => ?_⟩
  have h := (((Sh m).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hv.derivative L))
  change HasDerivAt (fun t => Sh m (η.U t (v-Sh (L:ℤ) v))) (Sh m (j-Sh (L:ℤ) j)) 0 at h
  simp only [←η.U_Sh,map_sub,Sh_add,add_comm m] at h
  simpa only [map_sub,Sh_add] using h

theorem CutDerivative.skew (hv : CutDerivative η v j) (hw : CutDerivative η w y) :
    ⟪j,w⟫_ℂ + ⟪v,y⟫_ℂ = 0 := by
  have h := (mixed_difference_limit hv.right hw.left).add (mixed_difference_limit hv.left hw.right)
  have he : 2*⟪j,w⟫_ℂ + 2*⟪v,y⟫_ℂ = 0 := by
    apply tendsto_nhds_unique h
    refine tendsto_const_nhds.congr fun L => ?_
    have hd := (hv.derivative L).inner ℂ (hw.derivative L)
    simp only [η.inner_U,η.U_zero] at hd
    rw [add_comm]
    exact (hasDerivAt_const (0 : ℝ) ⟪v-Sh (L:ℤ) v,w-Sh (L:ℤ) w⟫_ℂ).unique hd
  rwa [←mul_add,mul_eq_zero,or_iff_right (by norm_num : (2:ℂ) ≠ 0)] at he

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {q : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix ι ι ℂ} {lam : ℂ} {G : Gate ι d}

lemma row_increment_derivative (hη : η.Conserves q) (hs : SuthGate G η)
    (hc : G.ChargeGate Q q lam) (m : ℤ) :
    HasDerivAt (fun t => η.U t (G.bn Q m - G.bn Q (m+1)))
      ((G.Trow (η.jv q m) - η.jv q m) - (G.Trow (η.jv q (m+1)) - η.jv q (m+1))) 0 := by
  have hd := η.hasDerivAt_U_qv hη (m+1) 0
  rw [add_sub_cancel_right,η.U_zero] at hd
  have h := ((G.Trow.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd).sub hd
  change HasDerivAt (fun t => G.Trow (η.U t (qv q (m+1))) - η.U t (qv q (m+1)))
    (G.Trow (η.jv q m - η.jv q (m+1)) - (η.jv q m - η.jv q (m+1))) 0 at h
  have he : G.bn Q m - G.bn Q (m+1) = G.Trow (qv q (m+1)) - qv q (m+1) := by
    rw [G.Trow_qv hc,add_sub_cancel_right]
    abel
  rw [he]
  simp only [map_sub,←G.Trow_U η hs.telescopes]
  rw [map_sub] at h
  convert h using 1
  abel

theorem cut_derivative (hη : η.Conserves q) (hs : SuthGate G η)
    (hc : G.ChargeGate Q q lam) (hQ : trace Q = 0) :
    CutDerivative η (G.bn Q 0) (G.Trow (η.jv q 0) - η.jv q 0) := by
  have hj := η.jv_mem_H0 hη 0
  refine ⟨Cut.bn_centered _ hQ _,H0.sub_mem (G.Trow_mem_H0 hj) hj,fun L => ?_⟩
  rw [←Cut.bn_translate,map_sub,←G.Trow_Sh,η.Sh_jv,zero_add]
  induction L with
  | zero =>
    simp only [Nat.cast_zero,sub_self,map_zero]
    exact hasDerivAt_const 0 _
  | succ L ih =>
    rw [Nat.cast_succ]
    have h := ih.fun_add (row_increment_derivative hη hs hc (L:ℤ))
    simp only [←map_add,sub_add_sub_cancel] at h
    exact h

end Kpz.Profile.Optical
