module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp

/-!
# Matching the two length estimates at large colour number

Write `X d h x` for the norm with a difference quotient of step `h`
and `Y d x` for its derivative counterpart. The estimates compare
`X` with `Y` at small steps and compare different steps of `X`.
Their ranges overlap at `h = d^(-7/6)`. This yields the limit of the
derivative norms and a joint limit without any relation between the
growth rates of colour and length.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

def step (d : ℕ) : ℝ := (d : ℝ)^(-(7/6 : ℝ))

lemma step_pos {d : ℕ} (hd : 0 < d) : 0 < step d := by unfold step; positivity

lemma step_tendsto : Tendsto step atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/6)).comp tendsto_natCast_atTop_atTop

lemma step_length {d : ℕ} (hd : 0 < d) :
    step d ^ (-(3:ℝ)) = (d:ℝ)^(7/2:ℝ) := by
  rw [step,← Real.rpow_mul (by positivity)]
  norm_num

lemma d_step {d : ℕ} (hd : 0 < d) : d * step d = (d:ℝ)^(-(1/6:ℝ)) := by
  rw [step,← Real.rpow_one (d:ℝ),← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity)]
  norm_num

lemma step_le : ∀ᶠ d : ℕ in atTop, step d ≤ 1/(16*d) := by
  have he := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp
    tendsto_natCast_atTop_atTop).eventually_lt_const (by norm_num : (0:ℝ)<1/16)
  filter_upwards [he,eventually_gt_atTop 0] with d h hd
  change (d:ℝ)^(-(1/6:ℝ)) < _ at h
  rw [← d_step hd] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

def comparisonError (d : ℕ) (h : ℝ) :=
  (d:ℝ)^(-(1/2:ℝ)) * h^(-(25/64:ℝ)) + (d:ℝ)^(-(3/4:ℝ)) * h^(-(1/2:ℝ))

def derivativeError (p : ℝ) (d : ℕ) (h : ℝ) :=
  ((d:ℝ)*h)^(1/4:ℝ) * log (2*d/h)^p

def upperError (H : ℝ) := H^(1/8:ℝ) * log (2/H)

lemma comparison_step {d : ℕ} (hd : 0 < d) :
    comparisonError d (step d) = (d:ℝ)^(-(17/384:ℝ)) + (d:ℝ)^(-(1/6:ℝ)) := by
  unfold comparisonError step
  rw [← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
  norm_num

lemma comparison_vanish : Tendsto (fun d => comparisonError d (step d)) atTop (𝓝 0) := by
  have he := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<17/384)).add
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6))).comp tendsto_natCast_atTop_atTop
  rw [zero_add] at he
  exact he.congr' ((eventually_gt_atTop 0).mono fun _ hd => (comparison_step hd).symm)

lemma comparison_antitone {d : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    comparisonError d b ≤ comparisonError d a := by
  unfold comparisonError
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)) (by positivity))

lemma derivative_vanish (p : ℝ) :
    Tendsto (fun d => derivativeError p d (step d)) atTop (𝓝 0) := by
  have hu := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/6)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0:ℝ)<2)
  have he := ((isLittleO_log_rpow_rpow_atTop p (by norm_num : (0:ℝ)<1/52)).tendsto_div_nhds_zero.comp
    hu).const_mul (2^(1/52:ℝ))
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  have h0 : 0 < (d:ℝ) := by positivity
  have hq : 2*d/step d = 2*(d:ℝ)^(13/6:ℝ) := by
    rw [step,Real.rpow_neg h0.le,div_inv_eq_mul,mul_assoc,← Real.rpow_one (d:ℝ),
      ← Real.rpow_mul h0.le,← Real.rpow_add h0]
    norm_num
  simp only [Function.comp_apply,derivativeError,hq,d_step hd]
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul h0.le,
    ← Real.rpow_mul h0.le,show (-(1/6:ℝ))*(1/4) = -((13/6)*(1/52)) by norm_num,
    Real.rpow_neg h0.le]
  field_simp

lemma upper_vanish : Tendsto upperError (𝓝[>] 0) (𝓝 0) := by
  have hu := (tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have he := ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/8)).tendsto_div_nhds_zero.comp
    hu).const_mul (2^(1/8:ℝ))
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with H hH
  have hp : 0 < H := hH
  simp only [Function.comp_apply,upperError,div_eq_mul_inv,Real.rpow_one]
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.inv_rpow hp.le]
  field_simp

/-- One value of the exponent in the estimate between widths suffices.
We use β = 1/8. The derivative estimate compares every step at most
`h` to the derivative, with a cost depending only on the endpoint `h`. -/
structure Widths (X : ℕ → ℝ → ℝ → ℝ) (Y : ℕ → ℝ → ℝ) (Z : ℝ → ℝ) : Prop where
  iterated : ∀ K : Set ℝ, IsCompact K → ∀ ε > 0, ∀ᶠ H in 𝓝[>] (0:ℝ),
    ∀ᶠ d : ℕ in atTop, ∀ x ∈ K, |Z x - X d H x| < ε
  between : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ h H : ℝ, 0 < h → h ≤ H → H ≤ 1 → ∀ x : ℝ,
    |X d H x - X d h x| ≤ C * (upperError H + comparisonError d h)
  derivative : ∃ C p : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ h : ℝ, 0 < h → h ≤ 1/(16*d) → ∀ a : ℝ, 0 < a → a ≤ h → ∀ x : ℝ,
      |X d a x - Y d x| ≤ C * derivativeError p d h

variable {X : ℕ → ℝ → ℝ → ℝ} {Y : ℕ → ℝ → ℝ} {Z : ℝ → ℝ}

namespace Widths
variable (hw : Widths X Y Z)
include hw

lemma near {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ d : ℕ in atTop, ∀ h : ℝ, step d ≤ h → h ≤ H →
      ∀ x ∈ K, |Z x - X d h x| < ε := by
  obtain ⟨C,hC,hb⟩ := hw.between
  have e : 0 < ε/3 := by positivity
  have hv := (upper_vanish.const_mul C)
  rw [mul_zero] at hv
  have hp : ∀ᶠ H in 𝓝[>] (0:ℝ), 0 < H := self_mem_nhdsWithin
  have hm : ∀ᶠ H in 𝓝[>] (0:ℝ), H < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨H,ha,hH,hh,hi⟩ := ((hv.eventually_lt_const e).and
    (hp.and (hm.and (hw.iterated K hK _ e)))).exists
  have hc := comparison_vanish.const_mul C
  rw [mul_zero] at hc
  refine ⟨H,hH,?_⟩
  filter_upwards [hi,hb,hc.eventually_lt_const e,eventually_gt_atTop 0] with d hi' hb' hc' hd
  intro h hs hl x hx
  have hd' := step_pos hd
  have hu := hb' h H (hd'.trans_le hs) hl (le_of_lt hh) x
  have hv' := mul_le_mul_of_nonneg_left (comparison_antitone (d := d) hd' hs) hC.le
  linarith only [abs_sub_le (Z x) (X d H x) (X d h x),hi' x hx,hu,hv',ha,hc']

lemma small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ h : ℝ, 0 < h → h ≤ step d → ∀ x, |X d h x - Y d x| < ε := by
  obtain ⟨C,p,_,hb⟩ := hw.derivative
  have hv := (derivative_vanish p).const_mul C
  rw [mul_zero] at hv
  filter_upwards [step_le,hb,hv.eventually_lt_const he,eventually_gt_atTop 0] with d hs ha he' hd
  exact fun h hh hl x => (ha _ (step_pos hd) hs h hh hl x).trans_lt he'

theorem diagonal : TendstoLocallyUniformly (fun d => X d (step d)) Z atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  obtain ⟨H,hH,h⟩ := hw.near hK he
  filter_upwards [h,step_tendsto.eventually_lt_const hH] with d hd hs
  intro x hx
  rw [Real.dist_eq]
  exact hd _ le_rfl hs.le x hx

theorem fixed : TendstoLocallyUniformly Y Z atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have hh := tendstoLocallyUniformly_iff_forall_isCompact.mp hw.diagonal K hK
  rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
  intro ε he
  have e : 0 < ε/2 := by positivity
  filter_upwards [hh _ e,hw.small e,eventually_gt_atTop 0] with d hd hs hp
  intro x hx
  have h := hd x hx
  rw [Real.dist_eq] at h ⊢
  linarith only [abs_sub_le (Z x) (X d (step d) x) (Y d x),h,hs _ (step_pos hp) le_rfl x]

theorem joint {α : Type*} {l : Filter α} {d : α → ℕ} {h : α → ℝ}
    (hd : Tendsto d l atTop) (hh : Tendsto h l (𝓝[>] 0)) :
    TendstoLocallyUniformly (fun a => X (d a) (h a)) Z l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have hy := tendstoLocallyUniformly_iff_forall_isCompact.mp hw.fixed K hK
  rw [Metric.tendstoUniformlyOn_iff] at hy ⊢
  intro ε he
  have e : 0 < ε/2 := by positivity
  obtain ⟨H,hH,hl⟩ := hw.near hK he
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp hh
  filter_upwards [hp,hd.eventually hl,ht.eventually_lt_const hH,
    hd.eventually (hy _ e),hd.eventually (hw.small e)] with a ha hu hs hy' hf
  intro x hx
  rw [Real.dist_eq]
  rcases le_total (step (d a)) (h a) with hh'|hh'
  · exact hu _ hh' hs.le x hx
  have hxy := hy' x hx
  rw [Real.dist_eq] at hxy
  have hxy' := hf _ ha hh' x
  rw [abs_sub_comm] at hxy'
  linarith only [hxy,hxy',abs_sub_le (Z x) (Y (d a) x) (X (d a) (h a) x)]

theorem joint_length {α : Type*} {l : Filter α} {d : α → ℕ} {L : α → ℝ}
    (hd : Tendsto d l atTop) (hL : Tendsto L l atTop) :
    TendstoLocallyUniformly (fun a => X (d a) ((L a)^(-(1/3:ℝ)))) Z l := by
  apply hw.joint hd
  refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hL,?_⟩
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with a ha
  exact Real.rpow_pos_of_pos ha _

end Widths

lemma locally_square {α : Type*} {l : Filter α} {F : α → ℝ → ℝ}
    (h : TendstoLocallyUniformly F Z l) (hc : Continuous Z) :
    TendstoLocallyUniformly (fun a x => F a x ^ 2) (fun x => Z x ^ 2) l := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at h ⊢
  intro K hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  have he' : 0 < ε/(1+2*|C|) := by positivity
  have ht := Metric.tendstoUniformlyOn_iff.mp (h K hK)
  filter_upwards [ht _ zero_lt_one,ht _ he'] with i ha hb
  intro x hx
  have h1 := ha x hx
  have h2 := hb x hx
  rw [Real.dist_eq] at h1 h2 ⊢
  have h3 := hC x hx
  rw [Real.norm_eq_abs] at h3
  rw [sq_sub_sq,abs_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans_lt
    ((lt_div_iff₀' (by positivity : 0 < 1 + 2*|C|)).mp h2)
  have hh := abs_add_le (Z x) (F i x)
  rw [abs_sub_comm] at h1
  have hd := abs_add_le (F i x - Z x) (Z x)
  rw [sub_add_cancel] at hd
  linarith [le_abs_self C]

theorem Widths.fixed_square (hw : Widths X Y Z) (hc : Continuous Z) :
    TendstoLocallyUniformly (fun d x => Y d x ^ 2) (fun x => Z x ^ 2) atTop :=
  locally_square hw.fixed hc

theorem Widths.joint_square (hw : Widths X Y Z) (hc : Continuous Z)
    {α : Type*} {l : Filter α} {d : α → ℕ} {L : α → ℝ}
    (hd : Tendsto d l atTop) (hL : Tendsto L l atTop) :
    TendstoLocallyUniformly (fun a x => X (d a) ((L a)^(-(1/3:ℝ))) x ^ 2)
      (fun x => Z x ^ 2) l :=
  locally_square (hw.joint_length hd hL) hc

end Kpz.Profile.UniformColour
