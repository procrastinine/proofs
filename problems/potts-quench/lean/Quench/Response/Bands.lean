module

public import Quench.Response.Tails
public import Mathlib.Analysis.PSeries

/-!
# From frequency bands to decay at large energies

A unit momentum interval in a dyadic frequency band has mass at most C M^(b-1).
After summing the momentum intervals against an inverse square, an observable with
r additional powers of frequency decay therefore has a summable tail when b < 1+r.
The estimate treats the entire range above the microscopic cutoff as a single band.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped NNReal ENNReal

namespace Quench

def strip (k : ℝ) : Set Lab := {q | |q.1 - k| ≤ 1}

def shell (j : ℕ) : Set Lab := {q | (j : ℝ) ≤ |q.1| ∧ |q.1| ≤ j + 1}

def shellWeight (j : ℕ) := (1 : ℝ) / (j + 1) ^ 2

def shellConstant := 2 * ∑' j, shellWeight j

/-- Positive bounds for all translated unit intervals. -/
structure BandBounds (ν : ℕ → Measure Lab) (R : ℕ → ℝ) (C b : ℝ) : Prop where
  scale : ∀ n, 1 ≤ R n
  diverges : Tendsto R atTop atTop
  constant : 0 ≤ C
  dyadic : ∀ i k M, 1 ≤ M → M ≤ R i →
    ν i (band Prod.snd M ∩ strip k) ≤ ENNReal.ofReal (C * M ^ (b-1))
  terminal : ∀ i k, ν i (outer Prod.snd (R i) ∩ strip k) ≤
    ENNReal.ofReal (C * R i ^ (b-1))

def FrequencyDecay (w : Lab → ℝ) (r : ℝ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∀ q ∈ outer Prod.snd M, w q ≤ M ^ (-r) * spaceWeight q

variable {ν : ℕ → Measure Lab} {R : ℕ → ℝ} {C b r : ℝ} {w : Lab → ℝ}

theorem shellConstant_nonneg : 0 ≤ shellConstant := by
  unfold shellConstant shellWeight
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

theorem shellWeight_summable : Summable shellWeight := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact h

theorem shell_measurable (j : ℕ) : MeasurableSet (shell j) :=
  (measurableSet_le measurable_const continuous_fst.abs.measurable).inter
    (measurableSet_le continuous_fst.abs.measurable measurable_const)

theorem shell_subset (j : ℕ) : shell j ⊆ strip j ∪ strip (-j) := by
  rintro q ⟨h₁,h₂⟩
  rcases le_total 0 q.1 with h | h
  · rw [abs_of_nonneg h] at h₁ h₂
    exact Or.inl (show |q.1-j| ≤ 1 by rw [abs_le]; constructor <;> linarith)
  · rw [abs_of_nonpos h] at h₁ h₂
    exact Or.inr (show |q.1-(-j)| ≤ 1 by rw [abs_le]; constructor <;> linarith)

theorem shell_bound {j : ℕ} {q : Lab} (h : q ∈ shell j) :
    spaceWeight q ≤ shellWeight j := by
  rw [spaceWeight, softWeight, shellWeight, one_div, inv_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
  linarith [h.1]

theorem sum_strips {σ : Measure Lab} {S : Set Lab} (hS : MeasurableSet S)
    {D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hm : ∀ k, σ (S ∩ strip k) ≤ ENNReal.ofReal C)
    (hw : ∀ q ∈ S, w q ≤ D * spaceWeight q) :
    weighted w σ S ≤ ENNReal.ofReal (shellConstant * C * D) := by
  have hs : S ⊆ ⋃ j : ℕ, S ∩ shell j := by
    intro q hq
    exact mem_iUnion.mpr ⟨⌊|q.1|⌋₊,hq,Nat.floor_le (abs_nonneg _),(Nat.lt_floor_add_one _).le⟩
  have h₁ (j : ℕ) : σ (S ∩ shell j) ≤ ENNReal.ofReal (2*C) := by
    have h : S ∩ shell j ⊆ (S ∩ strip j) ∪ (S ∩ strip (-j)) := by
      rw [← inter_union_distrib_left]
      exact inter_subset_inter_right _ (shell_subset j)
    refine ((measure_mono h).trans (measure_union_le _ _)).trans ((add_le_add (hm _) (hm _)).trans_eq ?_)
    rw [two_mul, ENNReal.ofReal_add hC hC]
  have h₂ (j : ℕ) : weighted w σ (S ∩ shell j) ≤ ENNReal.ofReal (2*C*D*shellWeight j) := by
    have hp : 0 ≤ shellWeight j := by unfold shellWeight; positivity
    refine (weighted_le σ (hS.inter (shell_measurable j)) (C := D*shellWeight j)
      (fun q hq => (hw q hq.1).trans (mul_le_mul_of_nonneg_left (shell_bound hq.2) hD))).trans ?_
    refine (mul_le_mul_right (h₁ j) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc
    _ ≤ ∑' j, weighted w σ (S ∩ shell j) := (measure_mono hs).trans (measure_iUnion_le _)
    _ ≤ ∑' j, ENNReal.ofReal (2*C*D*shellWeight j) := tsum_le_tsum h₂
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by unfold shellWeight; positivity)
        (shellWeight_summable.mul_left _), tsum_mul_left, shellConstant]
      congr 1
      ring

theorem BandBounds.weighted_band (h : BandBounds ν R C b) (hw : FrequencyDecay w r)
    (i : ℕ) {M : ℝ} (hM : 1 ≤ M) (hR : M ≤ R i) :
    weighted w (ν i) (band Prod.snd M) ≤
      ENNReal.ofReal (shellConstant * C * M ^ (b-1-r)) := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  refine (sum_strips (band_measurable continuous_snd M)
    (mul_nonneg h.constant (Real.rpow_nonneg hp.le _)) (by positivity)
    (fun k => h.dyadic i k M hM hR) (fun q hq => hw M hM q hq.1)).trans_eq ?_
  rw [sub_eq_add_neg (b-1), Real.rpow_add hp]
  congr 1
  ring

theorem BandBounds.weighted_terminal (h : BandBounds ν R C b) (hw : FrequencyDecay w r)
    (i : ℕ) :
    weighted w (ν i) (outer Prod.snd (R i)) ≤
      ENNReal.ofReal (shellConstant * C * R i ^ (b-1-r)) := by
  have hp : 0 < R i := zero_lt_one.trans_le (h.scale i)
  refine (sum_strips (outer_measurable continuous_snd (R i))
    (mul_nonneg h.constant (Real.rpow_nonneg hp.le _)) (by positivity)
    (h.terminal i) (hw _ (h.scale i))).trans_eq ?_
  rw [sub_eq_add_neg (b-1), Real.rpow_add hp]
  congr 1
  ring

def tailFactor (C β : ℝ) :=
  shellConstant * C * ((1 - 2^β)⁻¹ + 1)

theorem tailFactor_nonneg (hC : 0 ≤ C) {β : ℝ} (hβ : β < 0) : 0 ≤ tailFactor C β := by
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hβ)
  have := shellConstant_nonneg
  unfold tailFactor
  positivity

theorem BandBounds.tail (h : BandBounds ν R C b) (hw : FrequencyDecay w r) (hb : b < 1+r)
    (i N : ℕ) (hN : 2^N ≤ R i) :
    weighted w (ν i) (outer Prod.snd (2^N)) ≤
      ENNReal.ofReal (tailFactor C (b-1-r) * (2^(b-1-r))^N) := by
  let β := b-1-r
  let d := (2:ℝ)^β
  let S := {q : Lab | |q.2| < R i}
  have hβ : β < 0 := by unfold β; linarith
  have hp : 0 < d := by unfold d; positivity
  have hd : d < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hβ
  have hC := mul_nonneg shellConstant_nonneg h.constant
  have h₁ (n : ℕ) : weighted w (ν i) (band Prod.snd (2^n) ∩ S) ≤
      ENNReal.ofReal (shellConstant * C * d^n) := by
    by_cases hnb : (2:ℝ)^n ≤ R i
    · refine (measure_mono inter_subset_left).trans ?_
      rw [show d^n = ((2:ℝ)^n)^β from (dyadic_power _ _).symm]
      exact h.weighted_band hw _ (one_le_pow₀ (by norm_num)) hnb
    · have h0 : band Prod.snd (2^n) ∩ S = ∅ :=
        eq_empty_of_forall_notMem fun _ hq => hnb (hq.1.1.trans hq.2.le)
      rw [h0, measure_empty]
      exact bot_le
  have h₂ := geometric_tail hC hp.le hd h₁ N
  have h₃ : weighted w (ν i) (outer Prod.snd (R i)) ≤ ENNReal.ofReal (shellConstant * C * d^N) := by
    refine (h.weighted_terminal hw i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ hC))
    rw [show d^N = ((2:ℝ)^N)^β from (dyadic_power _ _).symm]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hN hβ.le
  have hsub : outer Prod.snd (2^N) ⊆ (outer Prod.snd (2^N) ∩ S) ∪ outer Prod.snd (R i) := by
    intro q hq
    exact (lt_or_ge |q.2| (R i)).imp (fun h' => ⟨hq,h'⟩) id
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add h₂ h₃).trans_eq ?_)
  have h₄ := mul_nonneg hC (pow_nonneg hp.le N)
  rw [← ENNReal.ofReal_add (mul_nonneg h₄ (inv_nonneg.mpr (sub_nonneg.mpr hd.le))) h₄]
  change ENNReal.ofReal _ = ENNReal.ofReal (shellConstant*C*((1-d)⁻¹+1)*d^N)
  congr 1
  ring

theorem BandBounds.vanishing (h : BandBounds ν R C b) (hw : FrequencyDecay w r) (hb : b < 1+r) :
    VanishingTails (fun i => weighted w (ν i)) Prod.snd := by
  intro ε hε
  have hd := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
    (by linarith : b-1-r < 0)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hd).const_mul
    (tailFactor C (b-1-r))
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨2^N, one_le_pow₀ (by norm_num), ?_⟩
  filter_upwards [h.diverges.eventually (eventually_ge_atTop ((2:ℝ)^N))] with i hi
  exact (h.tail hw hb i N hi).trans (ENNReal.ofReal_le_ofReal (le_of_lt hN))

theorem spaceWeight_decay : FrequencyDecay spaceWeight 0 := by
  intro M _ q _
  simp

/-- There are no frequencies escaping to infinity at fixed scaled momentum.
The limiting spectral measure retains the spatial marginal. -/
theorem spatial_spectral_limit [∀ n, IsFiniteMeasure (ν n)] {D γ x A : ℝ}
    (hg : MarginalGrowth ν Prod.fst D b) (hD : 0 ≤ D) (h : BandBounds ν R C b) (hb : b < 1)
    (ht : Threshold ν atTop γ) (hγ : |γ| ≤ 1) (hf : LimitingFront ν atTop γ)
    (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    (hm : SpatialTests ν atTop (fun r => ↑(A * r ^ (-2*x)))) :
    WeightedLimit ν atTop spaceWeight (continuum γ x A) :=
  spatial_power_scaling ht hf spaceWeight_labWeight le_rfl hγ
    (fun i => spaceWeight_labWeight.integrable_finite (ν i))
    (hg.spatial_tight hD (by linarith) (h.vanishing spaceWeight_decay (by linarith)))
    hx hx' hA hm

end Quench
end
