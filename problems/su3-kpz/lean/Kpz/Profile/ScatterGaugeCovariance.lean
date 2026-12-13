import Kpz.Profile.ScatterGaugeInnovation
import Kpz.Profile.ScatterGaugeRadii

/-!
# Near orthogonality of the centred innovations

The innovation multiplier removes the spatial denominator of a row.
After centring, the sum of its mixed Gram entries over a full basis
of colours tends to zero with the ratio of spectral radii. This is
a finite-scale estimate for the actual row operators.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.LaxFamily
open Kpz.Fibre Kpz.Setting
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (W : RectangleModule κ d b t)
  (ha₁ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
  (hb₁ : 1 ≤ b) (hb : b < d) (ht : 1 ≤ t)
  {u v : ℝ} {q : Matrix (Fin d) (Fin d) ℂ} {V : unitaryGroup (ι × κ) ℂ}

include hs ht in
lemma innovation_mixed (hh : qᴴ = q) (hq : trace q = 0)
    (he : (R.evaluation ha.le).Exchanges (W.evaluation hb.le) u v V) :
    ⟪vector R S hS ha₁ ha q u,vector W S hS hb₁ hb q v⟫_ℂ =
      (((rowDenom a s u+rowDenom b t v-1)*changes R V q:ℝ):ℂ) := by
  rw [vector,vector,innovation_pair (left R S hS ha₁ ha q u) (left W S hS hb₁ hb q v)
    (predict R S hS ha₁ ha hs hh hq u) (predict W S hS hb₁ hb ht hh hq v),
    changes_pair hS R W ha₁ ha hb₁ hb hh hq he,spectral_real,spectral_real,Complex.conj_ofReal]
  push_cast
  rfl

include hs ht in
lemma fluctuation_mixed (hh : qᴴ = q) (hq : trace q = 0)
    (he : (R.evaluation ha.le).Exchanges (W.evaluation hb.le) u v V) :
    (⟪fluctuation hS R ha₁ ha q u,fluctuation hS W hb₁ hb q v⟫_ℂ).re =
      (rowDenom a s u+rowDenom b t v-1)*changes R V q /
        (rowVariance d a s*rowVariance d b t) - chi q := by
  have hγ := Complex.ofReal_ne_zero.mpr (rowVariance_pos S.two_le ha₁ ha hs).ne'
  have hδ := Complex.ofReal_ne_zero.mpr (rowVariance_pos S.two_le hb₁ hb ht).ne'
  have hj := congrArg (starRingEnd ℂ) (innovation_site hS R ha₁ ha hs hh hq u)
  rw [inner_conj_symm,map_mul,Complex.conj_ofReal,Complex.conj_ofReal] at hj
  have h : ⟪fluctuation hS R ha₁ ha q u,fluctuation hS W hb₁ hb q v⟫_ℂ =
      (((rowDenom a s u+rowDenom b t v-1)*changes R V q /
        (rowVariance d a s*rowVariance d b t) - chi q : ℝ):ℂ) := by
    rw [fluctuation,fluctuation,inner_sub_left,inner_sub_right,inner_sub_right,
      inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,map_inv₀,
      Complex.conj_ofReal,innovation_mixed hS R W ha₁ ha hs hb₁ hb ht hh hq he,
      hj,innovation_site hS W hb₁ hb ht hh hq,inner_qv_qv_self hh]
    push_cast
    field_simp
    ring
  rw [h,Complex.ofReal_re]

include hs in
lemma fluctuation_variance (hh : qᴴ = q) (hq : trace q = 0) (u : ℝ) :
    ‖fluctuation hS R ha₁ ha q u‖^2 =
      chi q*((2*rowDenom a s u-1)/rowVariance d a s - 1) := by
  have hp := rowVariance_pos S.two_le ha₁ ha hs
  have hγ := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [fluctuation,norm_sub_rev,norm_sub_sq (𝕜 := ℂ),inner_smul_right,
    innovation_site hS R ha₁ ha hs hh hq,mul_comm (chi q:ℂ),inv_mul_cancel_left₀ hγ,
    RCLike.re_to_complex,Complex.ofReal_re,norm_smul,mul_pow,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hp.le,innovation_size hS R ha₁ ha hs hh hq,
    ← inner_self_eq_norm_sq (𝕜 := ℂ),inner_qv_qv_self hh,RCLike.re_to_complex,Complex.ofReal_re]
  field_simp
  ring

include hs ht in
lemma gram_sum (he : (R.evaluation ha.le).Exchanges (W.evaluation hb.le) u v V) :
    (∑ i, (⟪fluctuation hS R ha₁ ha (S.V.T i) u,
      fluctuation hS W hb₁ hb (S.V.T i) v⟫_ℂ).re) =
      ((rowDenom a s u+rowDenom b t v-1)*aggregate S R V -
        n*S.V.cT*rowVariance d a s*rowVariance d b t)/(rowVariance d a s*rowVariance d b t) := by
  simp_rw [fun i => fluctuation_mixed hS R W ha₁ ha hs hb₁ hb ht
    (S.V.herm i) (S.V.trace_T i) he,fun i => (basis_charge S i).1]
  rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div]
  have hγ := rowVariance_pos S.two_le ha₁ ha hs
  have hδ := rowVariance_pos S.two_le hb₁ hb ht
  rw [mul_assoc _ (rowVariance d a s),mul_div_cancel_right₀ _ (mul_pos hγ hδ).ne']
  rfl

include hs ht in
theorem separated_gram (hz : 6*radius (halfWidth a s) u ≤ radius (halfWidth b t) v) :
    |∑ i, (⟪fluctuation hS R ha₁ ha (S.V.T i) u,
      fluctuation hS W hb₁ hb (S.V.T i) v⟫_ℂ).re| ≤
      6*(radius (halfWidth a s) u / radius (halfWidth b t) v)*(n*S.V.cT) := by
  obtain ⟨V,he⟩ := (R.evaluation ha.le).exists_exchange (W.evaluation hb.le) u v
  have hγ := rowVariance_pos S.two_le ha₁ ha hs
  have hδ := rowVariance_pos S.two_le hb₁ hb ht
  have hp := mul_pos hγ hδ
  rw [gram_sum hS R W ha₁ ha hs hb₁ hb ht he,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h := separated_radius (rowDenom_ge ha₁ hs u) (rowDenom_ge hb₁ ht v)
    (aggregate_nonneg R) (aggregate_radius hS R W ha.le hb.le he) hz
  exact h.trans_eq (by ring)

end Kpz.Profile.Cut.Contact
