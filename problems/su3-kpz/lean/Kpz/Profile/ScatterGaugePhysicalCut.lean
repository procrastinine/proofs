import Kpz.Profile.ScatterGaugeVariogram
import Kpz.Profile.ScatterGaugeCancellation

/-!
# Arbitrary overlapping observations in a single scattering word

Common suffix factors disappear both from the classical charge
difference and from its spectral expression. The estimate consequently
depends on the original number of labels only through the polynomial
comparison constant.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory ProbabilityTheory Kpz.Rows.Gate Kpz.LaxFamily Kpz.Fibre Kpz.Transport
open scoped ComplexConjugate ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {ι : Type} [Fintype ι] [DecidableEq ι] {l : ι → RowLabel}
  {A B L M X Y C Z : List ι} {N R : ℝ}

variable (J : JointRows hS q Q κ) (a : ι → Fin (d-1))

lemma factor_norm (l : ι → RowLabel) (N : ℝ) (L : List ι) (p : ℝ × Ω) :
    ‖J.listFactor a l N L p‖ = 1 := by
  induction L with
  | nil => exact norm_one
  | cons i L ih =>
    simp only [JointRows.listFactor,List.map_cons,List.prod_cons,norm_mul,J.unit,one_mul] at *
    exact ih

lemma factor_split (l : ι → RowLabel) (N : ℝ) (h : M.Perm (X ++ C)) (p : ℝ × Ω) :
    J.listFactor a l N M p = J.listFactor a l N X p * J.listFactor a l N C p := by
  unfold JointRows.listFactor
  rw [(h.map _).prod_eq,List.map_append,List.prod_append]

lemma cutDensity_cancel (l : ι → RowLabel) (N : ℝ)
    (h : Common A L B M X Y C Z) :
    cutDensity (J.listFactor a l N M) (J.listFactor a l N L) =
      cutDensity (J.listFactor a l N X) (J.listFactor a l N Y) := by
  funext p
  rw [cutDensity,cutDensity,factor_split J a l N h.last_right,
    factor_split J a l N h.first_right,← sub_mul,norm_mul,factor_norm,mul_one]

theorem physical_cut {T : (ι → Plane (Fin d)) → ι → Plane (Fin d)}
    (g : Geometry l R N) (hl : (A ++ L).Nodup)
    (h : Common A L B M X Y C Z) (hT : Reorders l (A ++ L) (B ++ M) T) :
    let F := J.listFactor a l N
    let μ := Measure.pi (planeLaws d (Cell.height ∘ a))
    Integrable (cutDensity (F M) (F L)) (brillouin ⊗ₘ κ) ∧
    |cutVariance N κ (F M) (F L) -
      (∫ p, (charge l Q M (T p) - charge l Q L p)^2 ∂μ)| ≤
      2 * costConstant Q * (1 + (Fintype.card ι : ℝ))^14 * R^15 * N^(-(1:ℝ)/6) := by
  intro F μ
  have hs := g.separated hl
  have hxy : Separated l (X ++ Y) := (List.pairwise_append.mp (h.separated hs)).1
  have hn : (X ++ Y).Nodup := List.Pairwise.imp
    (fun {_ _} hneq he => hneq (by rw [he])) hxy
  let b := Cell.height ∘ a
  have hb : ∀ i, b i ≤ d := fun i => (Cell.height_lt _).le
  have hv := orderPlanes_spec b X Y hxy (d := d)
  have he := exterior_cost hb g hn hv J.hermitian J.traceless
  have hi := list_variance J a g.unrounded g.scale_pos hn
  have hc := common_cost (planeLaws_invariant d b) h hs J.traceless hT hv
  have hd := cutDensity_cancel J a l N h
  have hv' : cutVariance N κ (F M) (F L) = cutVariance N κ (F X) (F Y) := by
    unfold cutVariance F
    rw [hd]
  refine ⟨hd.symm ▸ hi.1,?_⟩
  have hm : (∫ p, (charge l Q M (T p) - charge l Q L p)^2 ∂μ) =
      2*classicalCost (planeLaws d b) l Q X Y (orderPlanes b X Y d hxy) := by
    rw [← hc,classicalCost]
    change _ = 2*((∫ p, (charge l Q M (T p) - charge l Q L p)^2 ∂μ)/2)
    ring
  rw [hv',hm,hi.2,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Kpz.Profile.Gauge
