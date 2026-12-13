import Kpz.Profile.WaveModel
import Kpz.Profile.WaveComposition
import Kpz.Profile.ScatterFluctuation
import Kpz.Rows.Window

/-!
# The one-row spectral loss at arbitrary real rapidity

The geometric series for an auxiliary charge is valid at every rapidity.
For a rectangular representation its coefficient is the auxiliary
variance, which is known from the normalized trace of the generators.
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

theorem real_window {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    (F : LaxData S ι) (hF : F.R1) {s : ℕ} (hs : 1 ≤ s) [Nonempty (ι s)]
    (hκ : F.κ = 1) (hγ : 0 ≤ F.γ s) (hw : 1 ≤ F.W s)
    {y : Fin n → ℝ} (hy : S.V.act y ≠ 0) (u k : ℝ) :
    1 - (⟪ek (S.V.act y) k,(laxGate F hF s hs u).Tf k (ek (S.V.act y) k)⟫_ℂ).re ≤
      F.γ s * (u^2 + F.W s) * Dk k^2 := by
  have hh := S.V.act_herm y
  have ht := S.V.trace_act y
  have hχ := chi_pos hh hy
  have hc := chargeGate_lax F hF hs u y
  have hW : 1 ≤ u^2 + F.W s := by linarith [sq_nonneg u]
  have hp := zero_lt_one.trans_le hW
  have hl : laxLam F s u = 1 - 1/(u^2 + F.W s) := by rw [laxLam,hκ]
  have hl₀ : 0 ≤ laxLam F s u := by
    rw [hl]
    exact sub_nonneg.mpr (div_le_one_of_le₀ hW hp.le)
  have hl₁ : laxLam F s u < 1 := by rw [hl]; exact sub_lt_self _ (by positivity)
  have hn : ‖((laxLam F s u:ℝ):ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl₀]
    exact hl₁
  have he := (laxGate F hF s hs u).inner_ek_Tf_ek hc hh hy ht hn k
  have ha : ((chi (S.V.act y):ℝ):ℂ)⁻¹ *
      ((chi (S.V.act y) * (F.κ * F.γ s / (u^2 + F.W s)):ℝ):ℂ) =
      ((F.γ s / (u^2 + F.W s) : ℝ):ℂ) := by
    rw [hκ,one_mul,Complex.ofReal_mul,← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hχ.ne'),one_mul]
  rw [lax_A1 F hF hs u y,ha] at he
  have h := re_window (F.γ s/(u^2+F.W s)) (laxLam F s u) k
    (div_nonneg hγ hp.le) hl₀ hl₁
  rw [← he,hl,sub_sub_cancel] at h
  have e : 2 * (F.γ s/(u^2 + F.W s)) / (1/(u^2+F.W s))^2 =
      2 * (F.γ s * (u^2+F.W s)) := by field_simp
  rw [e,mul_assoc] at h
  exact le_of_mul_le_mul_left h zero_lt_two

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {a s : ℕ}

def fixedData (R : RectangleModule ι d a s) (hS : IsDefiningSU S) (ha : a ≤ d) :
    LaxData S (fun _ => ι) :=
  ⟨fun _ => R.aux S hS ha,2,fun _ => (a:ℝ)*s/d - (s-(a:ℝ))/2,
    fun _ => halfWidth a s ^ 2⟩

lemma fixedData_real (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (ha : a ≤ d) (ha₁ : 1 ≤ a) : (fixedData R hS ha).R1 :=
  fun _ _ => ⟨positive_width ha₁ s,R.zof_square S hS ha⟩

lemma fixedData_kappa (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (ha : a ≤ d) : (fixedData R hS ha).κ = 1 := by
  change (2:ℝ)^2 * S.V.cT * S.𝔤.Cadj / 2 = 1
  rw [hS.cV ⟨0,Casimir.dimension_pos hS⟩,hS.Cadj (Casimir.dimension_pos hS)]
  have hd := Casimir.dimension_real S
  field_simp

lemma fixedData_gamma (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (ha : a ≤ d) : (fixedData R hS ha).γ 1 = traceFactor d a s * d := by
  let b : Fin n := ⟨0,Casimir.dimension_pos hS⟩
  have h := ntr_aux_sq (fixedData R hS ha) 1 (Pi.single b 1)
  rw [Casimir.act_single,Casimir.act_single] at h
  change ntr ((R.aux S hS ha).T b * (R.aux S hS ha).T b) = _ at h
  rw [R.aux_T S hS ha b,R.ntr_action ha S.two_le (hS.1 b),hS.2.1 b b,ite_eq_left rfl] at h
  have he := congrArg Complex.re h
  rw [Complex.ofReal_re,Complex.re_ofReal_mul,chi,hS.2.1 b b,ite_eq_left rfl] at he
  norm_num at he
  have hd := Casimir.dimension_real S
  field_simp at he
  linarith

lemma rectangle_window (R : RectangleModule ι d a s) (hS : IsDefiningSU S)
    (ha : a ≤ d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) (u k : ℝ) :
    1 - (⟪ek q k,(R.realGate S hS ha ha₁ u).Tf k (ek q k)⟫_ℂ).re ≤
      (d:ℝ)/2 * s^2 * (u^2+halfWidth a s^2) * Dk k^2 := by
  obtain ⟨y,rfl⟩ := exists_site_charge hS hh ht
  have hγ : 0 ≤ (fixedData R hS ha).γ 1 := by
    rw [fixedData_gamma]
    exact mul_nonneg (traceFactor_nonneg S.two_le ha s) (by positivity)
  have hw : 1 ≤ (fixedData R hS ha).W 1 := by
    change 1 ≤ halfWidth a s ^ 2
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha₁
    exact one_le_pow₀ (by unfold halfWidth; linarith)
  have he := real_window _ (fixedData_real R hS ha ha₁) le_rfl (fixedData_kappa R hS ha)
    hγ hw hq u k
  apply he.trans
  change _ * (u^2+halfWidth a s^2) * Dk k^2 ≤ _
  gcongr
  rw [fixedData_gamma,show (d:ℝ)/2 * s^2 = (s:ℝ)^2/2 * d by ring]
  exact mul_le_mul_of_nonneg_right
    (traceFactor_le S.two_le ha le_rfl (by exact_mod_cast hs)) (by positivity)

lemma rectangular_window (hS : IsDefiningSU S)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (i : RowIndex d) (u k : ℝ) :
    1 - (⟪ek q k,fibOp (rectangularRows S hS i u) k (ek q k)⟫_ℂ).re ≤
      (d:ℝ)/2 * ((i.2+1:ℕ):ℝ)^2 *
      (u^2+halfWidth (i.1.val+1) (i.2+1)^2) * Dk k^2 :=
  rectangle_window (exteriorRectangle (row_height i) (i.2+1)) hS (row_height i)
    (Nat.succ_pos _) (Nat.succ_pos _) hh ht hq u k

variable {Q : Matrix (Fin d) (Fin d) ℂ}

namespace JointRows

variable [IsMarkovKernel κ] (J : JointRows hS q Q κ)

theorem row_mean (htr : trace q = 0) (i : RowIndex d) (u : ℝ) :
    ∀ᵐ k ∂brillouin, (∫ z, J.F (k,z) i u ∂κ k) =
      ⟪ek q k,fibOp (rectangularRows S hS i u) k (ek q k)⟫_ℂ := by
  have hm : Measurable (fun p => J.F p i u) :=
    J.measurable.comp (measurable_id.prodMk (measurable_const (a := (i,u))))
  have hf : ∀ k, Fibred k (rectangularRows S hS i u) := by
    intro k
    have h := (rectangularRows_real S hS).decay (i,true) u
    exact h.fibred (by positivity)
      (mul_pos (zero_lt_one.trans_le (Casimir.lengthConstant_one d)) (rowSpan_pos _ _)) k
  have h := (J.diagonal i u).conditional hm (fun p => J.unit p i u)
    hf (a := chargeFibre q htr) J.normalized
  filter_upwards [h] with k hk
  rw [ek,chargeFibre_eq htr]
  exact hk

theorem row_loss (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (i : RowIndex d) (u : ℝ) : ∀ᵐ k ∂brillouin,
    (∫ z, 1 - (J.F (k,z) i u).re ∂κ k) ≤
      (d:ℝ)/2 * ((i.2+1:ℕ):ℝ)^2 *
      (u^2+halfWidth (i.1.val+1) (i.2+1)^2) * Dk k^2 := by
  filter_upwards [J.row_mean ht i u] with k hk
  have hm : Measurable (fun z => J.F (k,z) i u) :=
    J.measurable.comp (((measurable_const (a := k)).prodMk measurable_id).prodMk
      (measurable_const (a := (i,u))))
  have hi : Integrable (fun z => J.F (k,z) i u) (κ k) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (.of_forall fun z => (J.unit _ _ _).le)
  have he : (∫ z, (J.F (k,z) i u).re ∂κ k) =
      (∫ z, J.F (k,z) i u ∂κ k).re := integral_re hi
  have hi' : Integrable (fun z => (J.F (k,z) i u).re) (κ k) := hi.re
  rw [integral_sub (integrable_const (1:ℝ)) hi',integral_const,probReal_univ,
    one_smul,he,hk]
  exact rectangular_window hS hh ht hq i u k

end JointRows

end Kpz.Profile.Cut
