module

public import Quench.Response.Scaling

/-!
# Quantitative control at large momentum or energy

A marginal bound with exponent b below two gives a summable upper bound on the
mass in dyadic intervals after weighting by (1 + |y|)⁻². The unused coordinate
does not have to be bounded. Separate tail bounds in the two coordinates suffice
for compactness of the joint spectrum.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped NNReal ENNReal

namespace Quench

def weighted (w : Lab → ℝ) (σ : Measure Lab) :=
  σ.withDensity (fun q => ENNReal.ofReal (w q))

def outer (e : Lab → ℝ) (M : ℝ) := {q | M ≤ |e q|}

def band (e : Lab → ℝ) (M : ℝ) := {q | M ≤ |e q| ∧ |e q| ≤ 2*M}

def MarginalGrowth (ν : ℕ → Measure Lab) (e : Lab → ℝ) (C b : ℝ) : Prop :=
  ∀ n M, 1 ≤ M → ν n {q | |e q| ≤ M} ≤ ENNReal.ofReal (C * M ^ b)

def VanishingTails (ν : ℕ → Measure Lab) (e : Lab → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, ν n (outer e M) ≤ ENNReal.ofReal ε

variable {ν : ℕ → Measure Lab} {σ : Measure Lab} {w e : Lab → ℝ}
  {C b d : ℝ} {S : Set Lab}

theorem weighted_le (σ : Measure Lab) (hs : MeasurableSet S) (h : ∀ q ∈ S, w q ≤ C) :
    weighted w σ S ≤ ENNReal.ofReal C * σ S := by
  rw [weighted, withDensity_apply _ hs, ← setLIntegral_const]
  exact setLIntegral_mono' hs (fun q hq => ENNReal.ofReal_le_ofReal (h q hq))

theorem dyadic_power (b : ℝ) (n : ℕ) : ((2:ℝ)^n) ^ b = (2 ^ b) ^ n := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]

theorem dyadic_band_cover (e : Lab → ℝ) (N : ℕ) :
    outer e (2^N) ∩ S ⊆ ⋃ j : ℕ, band e (2^(N+j)) ∩ S := by
  rintro q ⟨hq, hs⟩
  change (2:ℝ)^N ≤ |e q| at hq
  obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hq)
    (by norm_num : (1:ℝ) < 2)
  have hn : N ≤ n := Nat.le_of_lt_succ
    ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).lt_iff_lt.mp (hq.trans_lt h₂))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_succ'] at h₂
  exact mem_iUnion.mpr ⟨j, ⟨h₁, h₂.le⟩, hs⟩

theorem geometric_tail (hC : 0 ≤ C) (hd : 0 ≤ d) (hd' : d < 1)
    (h : ∀ n : ℕ, σ (band e (2^n) ∩ S) ≤ ENNReal.ofReal (C*d^n)) (N : ℕ) :
    σ (outer e (2^N) ∩ S) ≤ ENNReal.ofReal (C * d^N * (1-d)⁻¹) := by
  have hs := (summable_geometric_of_lt_one hd hd').mul_left (C*d^N)
  calc
    _ ≤ ∑' j : ℕ, σ (band e (2^(N+j)) ∩ S) :=
      (measure_mono (dyadic_band_cover e N)).trans (measure_iUnion_le _)
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (C*d^N*d^j) :=
      tsum_le_tsum fun j => by rw [mul_assoc, ← pow_add]; exact h _
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs, tsum_mul_left,
        tsum_geometric_of_lt_one hd hd']

theorem softWeight_large {y M : ℝ} (hM : 0 < M) (hy : M ≤ |y|) :
    softWeight y ≤ M⁻¹ ^ 2 :=
  pow_le_pow_left₀ (by positivity) (inv_anti₀ hM (by linarith : M ≤ 1+|y|)) _

theorem band_measurable (he : Continuous e) (M : ℝ) : MeasurableSet (band e M) :=
  (measurableSet_le measurable_const he.abs.measurable).inter
    (measurableSet_le he.abs.measurable measurable_const)

theorem outer_measurable (he : Continuous e) (M : ℝ) : MeasurableSet (outer e M) :=
  measurableSet_le measurable_const he.abs.measurable

theorem MarginalGrowth.band_bound (h : MarginalGrowth ν e C b) (he : Continuous e) (i n : ℕ) :
    weighted (softWeight ∘ e) (ν i) (band e (2^n)) ≤
      ENNReal.ofReal (C * 2^b * (2 ^ (b-2))^n) := by
  let M := (2:ℝ)^n
  have hm : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hp : 0 < M := by positivity
  have h₁ : ν i (band e M) ≤ ENNReal.ofReal (C * (2*M)^b) :=
    (measure_mono (show band e M ⊆ {q | |e q| ≤ 2*M} from fun _ hq => hq.2)).trans (h i _ (by linarith : 1 ≤ 2*M))
  refine (weighted_le (w := softWeight ∘ e) (ν i) (band_measurable he M)
    (fun _ hq => softWeight_large hp hq.1)).trans ?_
  refine (mul_le_mul_right h₁ _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← dyadic_power]
  change ENNReal.ofReal (M⁻¹ ^ 2 * (C*(2*M)^b)) = ENNReal.ofReal (C * 2^b * M ^ (b-2))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le, Real.rpow_sub hp, Real.rpow_two]
  congr 1
  ring

theorem MarginalGrowth.tail (h : MarginalGrowth ν e C b) (he : Continuous e)
    (hC : 0 ≤ C) (hb : b < 2) (i N : ℕ) :
    weighted (softWeight ∘ e) (ν i) (outer e (2^N)) ≤
      ENNReal.ofReal (C * 2^b * (2^(b-2))^N * (1-2^(b-2))⁻¹) := by
  have hd := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (sub_neg.mpr hb)
  simpa only [inter_univ] using geometric_tail (σ := weighted (softWeight ∘ e) (ν i))
    (e := e) (S := univ) (by positivity : 0 ≤ C * 2^b) (by positivity) hd
    (fun n => by rw [inter_univ]; exact h.band_bound he _ _) N

theorem MarginalGrowth.vanishing (h : MarginalGrowth ν e C b) (he : Continuous e)
    (hC : 0 ≤ C) (hb : b < 2) :
    VanishingTails (fun i => weighted (softWeight ∘ e) (ν i)) e := by
  intro ε hε
  have hd := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (sub_neg.mpr hb)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hd).const_mul (C*2^b)).mul_const
    (1-2^(b-2))⁻¹
  rw [mul_zero, zero_mul] at ht
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨2^N, one_le_pow₀ (by norm_num), .of_forall fun i =>
    (h.tail he hC hb i N).trans (ENNReal.ofReal_le_ofReal (le_of_lt hN))⟩

theorem MarginalGrowth.mass (h : MarginalGrowth ν e C b) (he : Continuous e)
    (hC : 0 ≤ C) (hb : b < 2) (i : ℕ) :
    weighted (softWeight ∘ e) (ν i) univ ≤
      ENNReal.ofReal (C + C*2^b*(1-2^(b-2))⁻¹) := by
  let U := {q | |e q| ≤ 1}
  have hm : MeasurableSet U := measurableSet_le he.abs.measurable measurable_const
  have hu : weighted (softWeight ∘ e) (ν i) U ≤ ENNReal.ofReal C := by
    refine (weighted_le _ hm (fun _ _ => softWeight_le_one _)).trans ?_
    simpa [U] using h i 1 le_rfl
  have hd := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (sub_neg.mpr hb)
  have ht := h.tail he hC hb i 0
  rw [pow_zero, pow_zero, mul_one] at ht
  have hsub : univ ⊆ U ∪ outer e 1 := fun q _ => le_total |e q| 1
  rw [ENNReal.ofReal_add hC (by have := sub_pos.mpr hd; positivity)]
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add hu ht)

theorem VanishingTails.compact (hp : VanishingTails ν Prod.fst)
    (he : VanishingTails ν Prod.snd) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set Lab, IsCompact K ∧ ∀ᶠ n in atTop, ν n Kᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨P,_,hP⟩ := hp (ε/2) (half_pos hε)
  obtain ⟨E,_,hE⟩ := he (ε/2) (half_pos hε)
  let K := Icc (-P) P ×ˢ Icc (-E) E
  refine ⟨K, isCompact_Icc.prod isCompact_Icc, ?_⟩
  have hsub : Kᶜ ⊆ outer Prod.fst P ∪ outer Prod.snd E := by
    intro q hq
    by_cases h : P ≤ |q.1|
    · exact Or.inl h
    · exact Or.inr (show E ≤ |q.2| from le_of_not_gt fun h' =>
        hq ⟨abs_le.mp (le_of_not_ge h), abs_le.mp h'.le⟩)
  filter_upwards [hP, hE] with i hi hj
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add hi hj).trans_eq ?_)
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem tight_of_tails {ρ : ℕ → FiniteMeasure Lab}
    (hm : ∀ n, (ρ n : Measure Lab) univ ≤ ENNReal.ofReal C)
    (hp : VanishingTails (fun n => (ρ n : Measure Lab)) Prod.fst)
    (he : VanishingTails (fun n => (ρ n : Measure Lab)) Prod.snd) :
    TightFamily ρ := by
  constructor
  · refine ⟨C.toNNReal, fun n => ?_⟩
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
    exact hm n
  intro ε hε
  obtain ⟨K,hK,hK'⟩ := hp.compact he (show 0 < (ε : ℝ) by exact_mod_cast hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hK'
  have hi (i : ℕ) : ∃ B, IsCompact B ∧ (ρ i : Measure Lab) Bᶜ ≤ ε := by
    obtain ⟨B,hB,hB'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (ρ i : Measure Lab))) ε (ENNReal.coe_pos.mpr hε)
    exact ⟨B,hB,hB' _ (mem_singleton _)⟩
  choose B hB hB' using hi
  let S := ⋃ i ∈ Iio N, B i
  refine ⟨K ∪ S, hK.union ((finite_Iio N).isCompact_biUnion fun i _ => hB i), fun n => ?_⟩
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rcases le_or_gt N n with hn | hn
  · refine (measure_mono (compl_subset_compl.mpr subset_union_left)).trans ?_
    simpa using hN n hn
  · have hs : B n ⊆ K ∪ S := (subset_iUnion₂_of_subset n (mem_Iio.mpr hn)
      (Subset.refl (B n))).trans subset_union_right
    exact (measure_mono (compl_subset_compl.mpr hs)).trans (hB' n)

theorem LabWeight.integrable_finite (hw : LabWeight w) (σ : Measure Lab) [IsFiniteMeasure σ] :
    Integrable w σ := by
  refine (integrable_const (μ := σ) (1:ℝ)).mono' hw.continuous.aestronglyMeasurable ?_
  exact ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hw.pos p).le]; exact hw.upper p

theorem MarginalGrowth.spatial_tight [∀ n, IsFiniteMeasure (ν n)]
    (h : MarginalGrowth ν Prod.fst C b) (hC : 0 ≤ C) (hb : b < 2)
    (he : VanishingTails (fun n => weighted spaceWeight (ν n)) Prod.snd) :
    TightFamily (fun n => tilt spaceWeight (ν n)
      (spaceWeight_labWeight.integrable_finite (ν n))) :=
  tight_of_tails (h.mass continuous_fst hC hb) (h.vanishing continuous_fst hC hb) he

theorem MarginalGrowth.temporal_tight [∀ n, IsFiniteMeasure (ν n)]
    (h : MarginalGrowth ν Prod.snd C b) (hC : 0 ≤ C) (hb : b < 2)
    (hp : VanishingTails (fun n => weighted timeWeight (ν n)) Prod.fst) :
    TightFamily (fun n => tilt timeWeight (ν n)
      (timeWeight_labWeight.integrable_finite (ν n))) :=
  tight_of_tails (h.mass continuous_snd hC hb) hp (h.vanishing continuous_snd hC hb)

end Quench
end
