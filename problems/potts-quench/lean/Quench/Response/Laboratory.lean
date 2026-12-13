module

public import Quench.Response.Tilt

/-!
# Passing the excitation threshold to a limit

We allow the measured spectra to have either sign of momentum and energy. In the
limit the tested speeds put all the mass in the cone. Projecting to its two null
energies is then lossless, even for a measure concentrated on a boundary ray.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped NNReal ENNReal

namespace Quench

/-- A point in laboratory coordinates consists of momentum p and energy E. -/
abbrev Lab := ℝ × ℝ

def laboratory (γ : ℝ) (p : Cone) : Lab :=
  (momentum p, (p.1 : ℝ) + (p.2 : ℝ) + γ * momentum p)

def rightEnergy (γ : ℝ) (q : Lab) := (q.2 - γ * q.1 + q.1) / 2

def leftEnergy (γ : ℝ) (q : Lab) := (q.2 - γ * q.1 - q.1) / 2

def projectCone (γ : ℝ) (q : Lab) : Cone :=
  ((rightEnergy γ q).toNNReal, (leftEnergy γ q).toNNReal)

def inside (γ : ℝ) (q : Lab) := |q.1| ≤ q.2 - γ * q.1

def excluded (γ M ε : ℝ) : Set Lab :=
  {q | |q.1| < M ∧ |q.2| < M ∧ q.2 - γ * q.1 < |q.1| - ε}

def spaceWeight (q : Lab) := softWeight q.1

def timeWeight (q : Lab) := softWeight q.2

/-- These bounds allow either the spatial or the temporal marginal to furnish
the weight. A larger weight can also be used for less regular observables. -/
structure LabWeight (w : Lab → ℝ) : Prop extends PositiveWeight w where
  upper : ∀ q, w q ≤ 1
  lower : ∀ q, min (spaceWeight q) (timeWeight q) ≤ w q

variable {γ : ℝ} {w : Lab → ℝ}

theorem laboratory_continuous (γ : ℝ) : Continuous (laboratory γ) := by
  unfold laboratory momentum
  fun_prop

theorem projectCone_continuous (γ : ℝ) : Continuous (projectCone γ) := by
  unfold projectCone rightEnergy leftEnergy
  fun_prop

theorem rightEnergy_lab (γ : ℝ) (p : Cone) : rightEnergy γ (laboratory γ p) = (p.1 : ℝ) := by
  simp only [rightEnergy, laboratory, momentum]
  ring

theorem leftEnergy_lab (γ : ℝ) (p : Cone) : leftEnergy γ (laboratory γ p) = (p.2 : ℝ) := by
  simp only [leftEnergy, laboratory, momentum]
  ring

theorem projectCone_lab (γ : ℝ) (p : Cone) : projectCone γ (laboratory γ p) = p := by
  simp [projectCone, rightEnergy_lab, leftEnergy_lab]

theorem laboratory_projectCone {q : Lab} (h : inside γ q) :
    laboratory γ (projectCone γ q) = q := by
  have hp := abs_le.mp h
  have hr : 0 ≤ rightEnergy γ q := by unfold rightEnergy; linarith
  have hl : 0 ≤ leftEnergy γ q := by unfold leftEnergy; linarith
  ext <;> simp only [laboratory, momentum, projectCone, Real.coe_toNNReal _ hr,
    Real.coe_toNNReal _ hl] <;> unfold leftEnergy rightEnergy <;> ring

theorem inside_lab (γ : ℝ) (p : Cone) : inside γ (laboratory γ p) := by
  simp only [inside, laboratory, momentum, abs_le]
  constructor <;> linarith [p.1.coe_nonneg, p.2.coe_nonneg]

theorem laboratory_energy_nonneg (hγ : |γ| ≤ 1) (p : Cone) :
    0 ≤ (laboratory γ p).2 := by
  have hh := abs_le.mp hγ
  simp only [laboratory, momentum]
  nlinarith [mul_nonneg (show 0 ≤ 1+γ by linarith) p.1.coe_nonneg,
    mul_nonneg (show 0 ≤ 1-γ by linarith) p.2.coe_nonneg]

theorem softWeight_le_one (t : ℝ) : softWeight t ≤ 1 := by
  unfold softWeight
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by simp))

theorem spaceWeight_labWeight : LabWeight spaceWeight :=
  ⟨⟨softWeight_continuous.comp continuous_fst, fun _ => softWeight_pos _⟩,
    fun _ => softWeight_le_one _, fun _ => min_le_left _ _⟩

theorem timeWeight_labWeight : LabWeight timeWeight :=
  ⟨⟨softWeight_continuous.comp continuous_snd, fun _ => softWeight_pos _⟩,
    fun _ => softWeight_le_one _, fun _ => min_le_right _ _⟩

theorem softWeight_product {u v y : ℝ} (hy : |y| ≤ 2 * (|u| + |v|)) :
    softWeight u * softWeight v ≤ 4 * softWeight y := by
  have hp : 0 < (1+|u|)*(1+|v|) := by positivity
  have h : ((1+|u|)*(1+|v|))⁻¹ ≤ 2*(1+|y|)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ hp]
    nlinarith [mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  simpa only [softWeight, mul_pow, mul_inv, show (2:ℝ)^2 = 4 by norm_num] using
    pow_le_pow_left₀ (by positivity) h 2

theorem LabWeight.pair_bound (hw : LabWeight w) (hγ : |γ| ≤ 1) (q : Lab) :
    softWeight (rightEnergy γ q) * softWeight (leftEnergy γ q) ≤ 4 * w q := by
  let a := rightEnergy γ q
  let b := leftEnergy γ q
  have h1 : q.1 = a - b := by unfold a b rightEnergy leftEnergy; ring
  have h2 : q.2 = a + b + γ*q.1 := by unfold a b rightEnergy leftEnergy; ring
  have hp : |q.1| ≤ |a| + |b| := h1 ▸ abs_sub _ _
  have he : |q.2| ≤ 2 * (|a| + |b|) := by
    calc
      |q.2| = |a+b+γ*q.1| := congrArg abs h2
      _ ≤ |a+b| + |γ*q.1| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        linarith [abs_add_le a b, mul_le_of_le_one_left (abs_nonneg q.1) hγ]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw.lower q) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  exact le_min (softWeight_product (by change |q.1| ≤ 2*(|a|+|b|); linarith [abs_nonneg q.1]))
    (softWeight_product he)

theorem LabWeight.weight_bound (hw : LabWeight w) (hγ : |γ| ≤ 1) (p : Cone) :
    weight p ≤ 4 * w (laboratory γ p) := by
  simpa only [rightEnergy_lab, leftEnergy_lab, softWeight, abs_of_nonneg p.1.coe_nonneg,
    abs_of_nonneg p.2.coe_nonneg, weight, mul_pow] using hw.pair_bound hγ (laboratory γ p)

variable {ι : Type*} {l : Filter ι} {ν : ι → Measure Lab}

/-- The bounded-window version of the threshold test. -/
def Threshold (ν : ι → Measure Lab) (l : Filter ι) (γ : ℝ) : Prop :=
  ∀ M ε : ℝ, 0 < M → 0 < ε → Tendsto (fun i => ν i (excluded γ M ε)) l (𝓝 0)

theorem excluded_open (γ M ε : ℝ) : IsOpen (excluded γ M ε) :=
  (isOpen_lt (f := fun q : Lab => |q.1|) (g := fun _ => M) (by fun_prop) continuous_const).inter
    ((isOpen_lt (f := fun q : Lab => |q.2|) (g := fun _ => M) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun q : Lab => q.2 - γ*q.1) (g := fun q => |q.1|-ε) (by fun_prop) (by fun_prop)))

theorem excluded_cover (γ : ℝ) :
    {q : Lab | ¬inside γ q} ⊆ ⋃ n : ℕ, excluded γ (n+1) (1/(n+1)) := by
  intro q hq
  have h : q.2-γ*q.1 < |q.1| := not_le.mp hq
  have hp : ∀ᶠ n : ℕ in atTop, |q.1| < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have he : ∀ᶠ n : ℕ in atTop, |q.2| < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  have hg := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (sub_pos.mpr h))
  obtain ⟨n,hn,h₁,h₂⟩ := (hp.and (he.and hg)).exists
  exact mem_iUnion.mpr ⟨n, by constructor; · linarith
                              constructor <;> linarith⟩

theorem LabWeight.tilt_le (hw : LabWeight w) {σ : Measure Lab} (hi : Integrable w σ) :
    (tilt w σ hi : Measure Lab) ≤ σ := by
  have h : σ.withDensity (fun q => ENNReal.ofReal (w q)) ≤ σ.withDensity (fun _ => 1) :=
    withDensity_mono (ae_of_all _ fun q => by simpa using ENNReal.ofReal_le_ofReal (hw.upper q))
  rw [withDensity_const, one_smul] at h
  exact h

theorem Threshold.support [l.NeBot] (h : Threshold ν l γ) (hw : LabWeight w)
    (hi : ∀ i, Integrable w (ν i)) {ρ : FiniteMeasure Lab}
    (ht : Tendsto (fun i => tilt w (ν i) (hi i)) l (𝓝 ρ)) :
    ∀ᵐ q ∂(untilt w ρ), inside γ q := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ q ∂(ρ : Measure Lab), inside γ q
  rw [ae_iff]
  refine measure_mono_null (excluded_cover γ) (measure_iUnion_null fun n => ?_)
  let U := excluded γ (n+1) (1/(n+1))
  have e : ρ U = 0 := by
    by_contra hn
    have hp : 0 < ρ U := pos_of_ne_zero hn
    have hb := (h (n+1) (1/(n+1)) (by positivity) (by positivity)).eventually
      (gt_mem_nhds (ENNReal.coe_pos.mpr (half_pos hp)))
    have h' : ρ U ≤ ρ U / 2 := by
      apply FiniteMeasure.apply_le_of_tendsto_of_isOpen ht (excluded_open _ _ _)
      filter_upwards [hb] with i hi'
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact (hw.tilt_le (hi i) U).trans (le_of_lt hi')
    exact (not_lt.mpr h') (half_lt_self hp)
  exact (FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure ρ U).symm.trans (by rw [e]; rfl)

theorem projectCone_recovers {σ : Measure Lab} (h : ∀ᵐ q ∂σ, inside γ q) :
    (σ.map (projectCone γ)).map (laboratory γ) = σ := by
  rw [Measure.map_map (laboratory_continuous _).measurable (projectCone_continuous _).measurable]
  exact (Measure.map_congr (h.mono fun _ hq => laboratory_projectCone hq)).trans Measure.map_id'

theorem LabWeight.integrable {μ : Measure Cone} (hw : LabWeight w)
    (hγ : |γ| ≤ 1) (hi : Integrable w (μ.map (laboratory γ))) : Integrable weight μ := by
  rw [integrable_map_measure hw.continuous.aestronglyMeasurable
    (laboratory_continuous _).aemeasurable] at hi
  refine (hi.const_mul 4).mono' weight_measurable.aestronglyMeasurable ?_
  exact ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (weight_pos p).le]
    exact hw.weight_bound hγ p

def labPacket (γ : ℝ) (f g : ℝ → ℝ) (q : Lab) :=
  packet f (rightEnergy γ q) * packet g (-leftEnergy γ q)

theorem labPacket_eq (γ : ℝ) (f g : ℝ → ℝ) (p : Cone) :
    labPacket γ f g (laboratory γ p) = pairPacket f g p := by
  rw [labPacket, rightEnergy_lab, leftEnergy_lab, pairPacket]

theorem labPacket_controlled (hw : LabWeight w) (hγ : |γ| ≤ 1)
    {f g : ℝ → ℝ} (hf : NullTest f) (hg : NullTest g) : Controlled w (labPacket γ f g) := by
  have hc : Continuous (labPacket γ f g) := by
    have hf' := hf.packet_continuous
    have hg' := hg.packet_continuous
    unfold labPacket rightEnergy leftEnergy
    fun_prop
  obtain ⟨C, hC⟩ := hf.packet_decay
  obtain ⟨D, hD⟩ := hg.packet_decay
  have hp : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have hq : 0 ≤ D := by simpa using (norm_nonneg _).trans (hD 0)
  refine ⟨hc, C * D * 4, ?_⟩
  intro q
  rw [labPacket, norm_mul]
  refine (mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC _))).trans ?_
  rw [mul_mul_mul_comm C _ D, abs_neg, mul_assoc (C*D)]
  exact mul_le_mul_of_nonneg_left (hw.pair_bound hγ q) (mul_nonneg hp hq)

open scoped ComplexConjugate in
/-- Vanishing measured commutator against compact product tests. It is only required
to vanish asymptotically, and the individual spectra may extend outside the cone. -/
def LimitingFront (ν : ι → Measure Lab) (l : Filter ι) (γ : ℝ) : Prop :=
  ∀ f g, NullTest f → NullTest g → Tendsto
    (fun i => conj (∫ q, labPacket γ f g q ∂(ν i)) - ∫ q, labPacket γ f g q ∂(ν i)) l (𝓝 0)

theorem LimitingFront.spacelike [l.NeBot] (hf : LimitingFront ν l γ)
    (hw : LabWeight w) (hγ : |γ| ≤ 1) (hi : ∀ i, Integrable w (ν i)) {ρ : FiniteMeasure Lab}
    (ht : Tendsto (fun i => tilt w (ν i) (hi i)) l (𝓝 ρ)) {μ : Measure Cone}
    (he : μ.map (laboratory γ) = untilt w ρ) : Spacelike μ := by
  intro f g h₁ h₂
  have hc := labPacket_controlled hw hγ h₁ h₂
  have h := hc.tendsto_of_tilt hw.toPositiveWeight hi ht
  rw [← he, integral_map (laboratory_continuous _).aemeasurable
    hc.continuous.aestronglyMeasurable] at h
  simp only [labPacket_eq] at h
  exact sub_eq_zero.mp (tendsto_nhds_unique (((continuous_conj.tendsto _).comp h).sub h)
    (hf f g h₁ h₂))

theorem cone_limit [l.NeBot] (ht : Threshold ν l γ) (hf : LimitingFront ν l γ)
    (hw : LabWeight w) (hγ : |γ| ≤ 1) (hi : ∀ i, Integrable w (ν i)) {ρ : FiniteMeasure Lab}
    (hl : Tendsto (fun i => tilt w (ν i) (hi i)) l (𝓝 ρ)) :
    ∃ μ : Measure Cone, μ.map (laboratory γ) = untilt w ρ ∧ Integrable weight μ ∧ Spacelike μ := by
  have he := projectCone_recovers (ht.support hw hi hl)
  refine ⟨_, he, hw.integrable hγ ?_, hf.spacelike hw hγ hi hl he⟩
  rw [he]
  exact hw.untilt_integrable ρ

end Quench
end
