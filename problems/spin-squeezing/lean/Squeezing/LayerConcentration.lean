module

public import Squeezing.LayerEnvelope
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Concentration of the measured spin

Polynomial factors in the volume are allowed in the bound on the
probability of leaving any fixed neighborhood of the ordered radius.
In particular the estimates continue to hold after summing over all
allowed charges, and for temperatures that vary with the volume.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter
open scoped Topology

variable {n : ℕ} {u v m ε δ : ℝ} {U : ℕ → ℝ}

def rare (n : ℕ) (v m ε : ℝ) :=
  (∑ j ∈ Finset.range (n+1) with ε ≤ |radius n j-m|, bare n v j) / total n v

theorem rare_nonneg (hn : 0 < n) (v m ε : ℝ) : 0 ≤ rare n v m ε :=
  div_nonneg (Finset.sum_nonneg fun _ _ => bare_nonneg _ _ _) (total_pos hn v).le

theorem rare_bound (hn : 0 < n) (hu : 0 < u)
    (hgap : ∀ s ∈ Set.Icc (0:ℝ) (1/2), ε ≤ |s-m| → pressure u s + δ ≤ pressure u m)
    (hv : |v-u| ≤ δ/4) :
    rare n v m ε ≤ (volume n+1)^2*Real.exp (u/2 + (-(δ/2))*volume n) := by
  let A := (Finset.range (n+1)).filter fun j => ε ≤ |radius n j-m|
  let B := (volume n+1)*Real.exp (u/2 + (-(δ/2))*volume n)*total n v
  have h := volume_pos hn
  have hz := total_pos hn v
  have hp : 0 ≤ B := by unfold B; positivity
  have ht (j : ℕ) (hj : j ∈ A) : bare n v j ≤ B := by
    obtain ⟨hj',hh⟩ := Finset.mem_filter.mp hj
    apply (finite_bound hn hj' hu (hgap _ (radius_bound hn hj') hh) v).trans
    unfold B
    apply mul_le_mul_of_nonneg_right _ hz.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    linear_combination (2*volume n)*hv
  have hc : (A.card:ℝ) ≤ volume n+1 := by
    have hh : A.card ≤ n+1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (Finset.card_range _)
    have hs : (A.card:ℝ) ≤ n+1 := by exact_mod_cast hh
    unfold volume
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [rare,div_le_iff₀ hz]
  apply (Finset.sum_le_sum ht).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc hp).trans_eq
  unfold B
  ring

theorem volume_grows : Tendsto volume atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)

theorem volume_large : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0

theorem volume_one (hn : 0 < n) : 1 ≤ volume n := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold volume
  linarith

theorem inv_volume : Tendsto (fun n => 1/volume n) atTop (𝓝 0) := by
  simpa only [one_div,Function.comp_apply] using!
    (tendsto_inv_atTop_zero.comp volume_grows)

theorem polynomial_decay (k : ℕ) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Tendsto (fun n => (volume n+1)^k*Real.exp (a+(-c)*volume n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => volume n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show volume n ≤ volume n+1 by linarith) volume_grows
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) c hc).comp hh).mul_const
    (Real.exp (a+c))
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards with n
  rw [Function.comp_apply,Real.rpow_natCast,mul_assoc,←Real.exp_add]
  ring_nf

theorem tail (ho : Ordered u m) (hU : Tendsto U atTop (𝓝 u)) (he : 0 < ε)
    (k : ℕ) :
    Tendsto (fun n => (volume n+1)^k*rare n (U n) m ε) atTop (𝓝 0) := by
  obtain ⟨d,hd,hg⟩ := ho.gap he
  have h := (hU.sub_const u).abs
  rw [sub_self,abs_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (polynomial_decay (k+2) (half_pos hd) (u/2))
  · filter_upwards [volume_large] with n hn
    have := volume_pos hn
    exact mul_nonneg (by positivity) (rare_nonneg hn _ _ _)
  · filter_upwards [volume_large,h.eventually (eventually_lt_nhds
      (show 0 < d/4 by positivity))] with n hn h'
    have := volume_pos hn
    rw [pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (rare_bound hn ho.positive hg h'.le) (by positivity)

def radiusMean (n : ℕ) (u : ℝ) :=
  (∑ j ∈ Finset.range (n+1), bare n u j * density n j) / total n u

theorem radiusMean_bounds (hn : 0 < n) (u : ℝ) :
    0 ≤ radiusMean n u ∧ radiusMean n u ≤ 1 := by
  have hz := total_pos hn u
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ hj =>
      mul_nonneg (bare_nonneg _ _ _) (density_bound hn hj).1) hz.le
  · rw [radiusMean,div_le_iff₀ hz,one_mul]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_of_le_one_right (bare_nonneg _ _ _) (density_bound hn hj).2

theorem radiusMean_bound (hn : 0 < n) (ho : Ordered u m) (v : ℝ) (he : 0 < ε) :
    |radiusMean n v - m^2| ≤ ε + 1/volume n + rare n v m ε := by
  have h := volume_pos hn
  have hz := total_pos hn v
  have hm := ho.bound
  have hm' := ho.radius
  have ht (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      |density n j - m^2| ≤ ε + 1/volume n + if ε ≤ |radius n j-m| then 1 else 0 := by
    split_ifs with he'
    · obtain ⟨hl,hr⟩ := density_bound hn hj
      rw [abs_le]
      constructor <;> nlinarith [show 0 ≤ 1/volume n by positivity]
    obtain ⟨hl,hr⟩ := radius_bound hn hj
    have h₁ : |radius n j^2 - m^2| ≤ ε := by
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ radius n j + m by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (lt_of_not_ge he').le
    have h₂ := div_le_div_of_nonneg_right (show radius n j ≤ 1 by linarith) h.le
    rw [density_eq hn,add_zero,abs_le]
    rw [abs_le] at h₁
    constructor <;> linarith [show 0 ≤ radius n j/volume n by positivity]
  rw [radiusMean,div_sub' hz.ne',abs_div,abs_of_pos hz,rare,add_div' _ _ _ hz.ne',
    div_le_div_iff_of_pos_right hz,total,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,
    Finset.sum_filter,←Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hb := bare_nonneg n v j
  have ht' := ht j hj
  rw [←mul_sub,abs_mul,abs_of_nonneg hb]
  split_ifs at ht' ⊢ <;> linear_combination bare n v j*ht'

theorem radiusMean_limit (ho : Ordered u m) (hU : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => radiusMean n (U n)) atTop (𝓝 (m^2)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have h := inv_volume.add (tail ho hU (half_pos he) 0)
  simp only [pow_zero,one_mul,add_zero] at h
  filter_upwards [volume_large,h.eventually (eventually_lt_nhds (half_pos he))] with n hn ht
  rw [Real.dist_eq]
  linarith only [ht,radiusMean_bound hn ho (U n) (half_pos he)]

end Squeezing.Layer.Thermal
