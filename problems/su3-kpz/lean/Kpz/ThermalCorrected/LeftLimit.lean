import Kpz.ThermalCorrected.LeftField

/-!
# The two ends in the presence of a field

Pair the charge on the left half with the two end operators.
At the far end, decay of correlations makes the pairing vanish.
At the near end the limit is unchanged by the field on the last site.
-/

noncomputable section
open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalTransport.FiniteRow

variable {d n r : ℕ} [NeZero d] {η : Bond d} {p q : One d} {β t : ℝ}

variable {m : ℕ} {W V : ∀ n, Obs d (n+1)} {C : ℝ}

private theorem linear_decay_limit {u : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ᶠ i : ℕ in atTop, ‖u i‖ ≤ (2*(i:ℝ)+1)*D*ρ^(i/4)) :
    Tendsto u atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 hρ.le hρ'
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ'
  have ht : Tendsto (fun k : ℕ => (8*(k:ℝ)+7)*D*ρ^k) atTop (𝓝 0) := by
    have hh := ((h₁.const_mul 8).add (h₂.const_mul 7)).mul_const D
    simp only [mul_zero,add_zero,zero_mul,pow_one] at hh
    exact hh.congr fun k => by ring
  refine squeeze_zero_norm' ?_ (ht.comp (Nat.tendsto_div_const_atTop (n:=4) (by norm_num)))
  filter_upwards [h] with i hi
  have hk : 2*(i:ℝ)+1 ≤ 8*(↑(i/4):ℝ)+7 := by exact_mod_cast (show 2*i+1 ≤ 8*(i/4)+7 by omega)
  exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hD) (by positivity))

theorem first_half_limit (η : Bond d) (β : ℝ) (hp : pᴴ = p) (hq : qᴴ = q)
    (hz : ZeroSpin η β q) (h : FirstTerm W q m) :
    Tendsto (fun i => gibbs (η.HZ 0 (2*i+1) + loc (Fin.last (2*i)) p) β
      (left (centralCut i) q * W (2*i))) atTop (𝓝 (edgeResponse η β W q : ℂ)) := by
  let X (i : ℕ) := left (centralCut i) q * W (2*i)
  have h₀ : LastSites (d:=d) (fun _ => 0) 0 0 := ⟨fun _ _ => Avoid.zero,fun _ _ => (norm_zero).le⟩
  have ht : Tendsto (fun i : ℕ => 2*i) atTop atTop := tendsto_atTop_mono
    (f:=id) (by intro i; dsimp; omega) tendsto_id
  have h₁ : Tendsto (fun i => gibbs (η.HZ 0 (2*i+1)) β (X i)) atTop
      (𝓝 (edgeResponse η β W q : ℂ)) := by
    have hu := ((edgeResponse_complex_limit hq hz h).comp ht).sub (edgeLoss_tendsto hz h.toFirstSites h₀)
    rw [sub_zero] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_ge_atTop (m+1)] with i hi
    have he := edgeLoss_value (V:=fun _ => 0) η β q h.toFirstSites (k:=centralCut i)
      (h.spin _ (by omega)) (by omega) (by simp only [centralCut]; omega)
    rw [sub_zero] at he
    exact he.symm
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η (β/2))
  let ρ := max (1/2:ℝ) L.q⁻¹
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ' : ρ < 1 := max_lt (by norm_num) (inv_lt_one_of_one_lt₀ L.rate)
  have hP := boundaryPrice_pos L ‖p‖
  have he : Tendsto (fun i => gibbs (η.HZ 0 (2*i+1) + loc (Fin.last (2*i)) p) β (X i) -
      gibbs (η.HZ 0 (2*i+1)) β (X i)) atTop (𝓝 0) := by
    refine linear_decay_limit hρ hρ' (boundaryPrice L ‖p‖ * ‖q‖ * ‖W m‖) (by positivity) ?_
    filter_upwards [eventually_ge_atTop (m+12)] with i hi
    have hw : Before (centralCut i).val (X i) :=
      (left_before_cut _ _).mul ((h.before _ (by omega)).weaken (by simp only [centralCut]; omega))
    refine (last_field_change η β hp L (le_max_left _ _) (le_max_right _ _) hw
      (r:=i/4) (by simp only [centralCut]; omega)).trans ?_
    have hb : ‖X i‖ ≤ ((↑(2*i):ℝ)+1)*‖q‖*‖W m‖ :=
      (norm_mul_le _ _).trans (mul_le_mul (left_cut_norm _ _) (h.toFirstSites.norm (by omega))
        (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hP.le)
      (pow_nonneg hρ.le _)).trans_eq ?_
    push_cast
    ring
  have hu := he.add h₁
  rw [zero_add] at hu
  exact hu.congr fun i => sub_add_cancel _ _

theorem last_half_limit (η : Bond d) (β : ℝ) (hp : pᴴ = p) (hc : η.Conserves p)
    (hz : ∀ n, ∀ i : Fin (n+1), gibbs (fieldEnergy η β p n) 1 (loc i q) = 0)
    (h : LastSites V m C) :
    Tendsto (fun i => gibbs (fieldEnergy η β p (2*i)) 1
      (left (centralCut i) q * V (2*i))) atTop (𝓝 0) := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η (β/2))
  have hC : 0 ≤ C := (norm_nonneg _).trans (h.bound m le_rfl)
  have hρ := L.qpos
  have hL := L.coeff_pos
  refine linear_decay_limit (inv_pos.mpr hρ) (inv_lt_one_of_one_lt₀ L.rate)
    (L.coeff*‖q‖*C) (by positivity) ?_
  filter_upwards [eventually_ge_atTop (2*m+8)] with i hi
  have h₀ : gibbs (fieldEnergy η β p (2*i)) 1 (left (centralCut i) q) = 0 := by
    rw [left,gibbs_sum]
    exact sum_eq_zero fun j _ => hz _ j
  have hs := polarized_decay η univ hc hp L le_rfl (left_before_cut q (centralCut i))
    (h.after (2*i) (by omega)) (by omega) (t:=i/4) (Or.inr (by simp only [centralCut]; omega))
  rw [← fieldEnergy_all,connected,h₀,zero_mul,sub_zero] at hs
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hρ _)]
  have hb := left_cut_norm q (centralCut i)
  push_cast at hb
  refine hs.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hb hL.le)
    (h.bound _ (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem first_tail_limit (η : Bond d) (β : ℝ) (hp : pᴴ = p) (hc : η.Conserves p)
    (hz : ∀ n, ∀ i : Fin (n+1), gibbs (fieldEnergy η β p n) 1 (loc i q) = 0) :
    Tendsto (fun i => gibbs (fieldEnergy η β p (2*i)) 1
      (loc 0 q * ∑ j ∈ (Iio (centralCut i))ᶜ, loc j q)) atTop (𝓝 0) := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound η (β/2))
  have hρ := L.qpos
  have hL := L.coeff_pos
  refine linear_decay_limit (inv_pos.mpr hρ) (inv_lt_one_of_one_lt₀ L.rate)
    (L.coeff*‖q‖*‖q‖) (by positivity) ?_
  filter_upwards [eventually_ge_atTop 8] with i hi
  have ht : After (centralCut i).val (∑ j ∈ (Iio (centralCut i))ᶜ, loc j q) := by
    refine Avoid.sum _ _ fun j hj => (loc_after j q).weaken ?_
    rw [mem_compl,mem_Iio,not_lt] at hj
    exact hj
  have hs := polarized_decay η univ hc hp L le_rfl (loc_before 0 q)
    ht (centralCut i).isLt.le (t:=i/4) (Or.inr (by simp only [centralCut,Fin.val_zero]; omega))
  rw [← fieldEnergy_all,connected,hz,zero_mul,sub_zero] at hs
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hρ _)]
  have hb : ‖∑ j ∈ (Iio (centralCut i))ᶜ, loc j q‖ ≤ (2*(i:ℝ)+1)*‖q‖ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => Kpz.Experiment.norm_loc_op_le j q).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact_mod_cast (card_le_univ (Iio (centralCut i))ᶜ).trans_eq (Fintype.card_fin _)
  refine hs.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    (Kpz.Experiment.norm_loc_op_le _ _) hL.le) hb (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

end Kpz.ThermalTransport.FiniteRow
