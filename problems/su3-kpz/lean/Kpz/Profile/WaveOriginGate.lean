import Kpz.Profile.WaveSutherland

/-!
# Two exact overlaps for the fundamental row

For a rectangle with both sides one, the variance ratio and the
squared half-width are one. The two-site current overlap follows
from the Sutherland relation for this representation.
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


namespace Origin

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (R : RectangleModule ι d 1 1)

lemma unit_variance (hS : IsDefiningSU S) (ha : 1 ≤ d) :
    (fixedData R hS ha).γ 1 = 1 := by
  rw [fixedData_gamma,traceFactor]
  have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
  have h : (d:ℝ)^2 - 1 ≠ 0 := by nlinarith
  norm_num
  field_simp
  ring

lemma current_eq (hP : S.h = swapM) (q : Matrix (Fin d) (Fin d) ℂ) (x : ℤ) :
    (bondOf S).jv q x = jv q x := by
  have he : (bondOf S).h = (swapBond d).h := by
    change toCfg S.h = _
    rw [hP,toCfg_swapM,swapBond_h]
  rw [← jv_swap,Bond.jv,Bond.jv,Bond.jcur2,Bond.jcur2,he]

lemma charge_overlaps (hS : IsDefiningSU S) (hP : S.h = swapM) (ha : 1 ≤ d)
    (y : Fin n → ℝ) (u : ℝ) :
    let Q := S.V.act y
    let b := (R.realGate S hS ha le_rfl u).bn (R.action Q) 0
    ‖b‖^2 ≤ chi Q ∧
    ⟪qv Q 0,b⟫_ℂ = ((chi Q * (1/(u^2+1)):ℝ):ℂ) ∧
    ⟪jv Q (-1),b⟫_ℂ = ((chi Q * (2*u/(u^2+1)^2):ℝ):ℂ) := by
  intro Q b
  let F := fixedData R hS ha
  have hF : F.R1 := fixedData_real R hS ha le_rfl
  have hF' : F.R2 := fixedData_sutherland R hS hP ha
  let G := laxGate F hF 1 le_rfl u
  let X := (F.aux 1).act y
  have hb : b = G.bn X 0 := by
    unfold b Q
    rw [← R.aux_act S hS ha]
    rfl
  have hγ : F.γ 1 = 1 := unit_variance R hS ha
  have hκ : F.κ = 1 := fixedData_kappa R hS ha
  have hW : F.W 1 = 1 := by change halfWidth 1 1 ^ 2 = _; norm_num [halfWidth]
  have h := chargeGate_lax F hF le_rfl u y
  rw [hb]
  constructor
  · refine (pow_le_pow_left₀ (norm_nonneg _) (G.norm_bn_le (Q := X) 0) 2).trans_eq ?_
    have hx : Xᴴ = X := (F.aux 1).act_herm y
    change normalizedHS X ^ 2 = _
    rw [normalizedHS_sq,hx]
    have he : tauA (X*X) = ((chi Q : ℝ):ℂ) := by
      have h' := ntr_aux_sq F 1 y
      rw [hγ,one_mul] at h'
      exact h'
    rw [he,Complex.ofReal_re]
  constructor
  · have he := G.inner_qv_bn h (S.V.trace_act y) 0
    rw [ite_eq_left le_rfl,Int.toNat_zero,pow_zero,one_mul,lax_A1 F hF le_rfl u y,hκ,hγ,hW,one_mul] at he
    exact he
  · have he := G.inner_jv_bn (bondOf S) h 1
    rw [ite_eq_left le_rfl,sub_self,Int.toNat_zero,pow_zero,one_mul,lax_g F hF hF' le_rfl u y,
      hκ,hγ,hW,mul_one,mul_one,current_eq hP,bn_translate,inner_Sh,Sh_jv,zero_add] at he
    exact he

end Origin
end Kpz.Profile.Cut
