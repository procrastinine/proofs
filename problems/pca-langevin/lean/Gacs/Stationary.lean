import Gacs.PositiveRates

/-!
# Stationary laws and cycles of a noisy automaton

A single update is a continuous map on the space of probability laws
on configurations. Cesàro limits along a subsequence of times separated
by a fixed period give an invariant law for that power of the update.
Uniform estimates on any number of clopen observations survive the limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section

namespace Gacs.PCA

variable {S : Type*}

abbrev State (S : Type*) [MeasurableSpace S] := ProbabilityMeasure (ℤ → S)

/-- Apply a fresh independent row of local random tables. -/
def tick (d : Draw S) : ℤ → S :=
  fun x => d.2 x (d.1 (x-1), d.1 x, d.1 (x+1))

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]

theorem measurable_tick : Measurable (tick (S := S)) := by
  apply Measurable.of_eval
  intro x
  have h (y) : Measurable (fun d : Draw S => d.1 y) := (measurable_pi_apply y).comp measurable_fst
  have g : Measurable (fun d : Draw S => d.2 x) := (measurable_pi_apply x).comp measurable_snd
  exact (measurable_of_countable (fun p : Table S × (S × S × S) => p.1 p.2)).comp
    (g.prodMk ((h (x-1)).prodMk ((h x).prodMk (h (x+1)))))

variable (P : TransitionMatrix S)

def evolve (ν : State S) : State S :=
  (ν.prod (⟨rowLaw P, row_prob P⟩ : ProbabilityMeasure _)).map tick

omit [MeasurableSingletonClass S] [Fintype S] in
theorem evolve_coe (ν : State S) :
    (evolve P ν : Measure (ℤ → S)) = ((ν : Measure _).prod (rowLaw P)).map tick := rfl

set_option maxHeartbeats 600000 in
theorem marginal (ν : State S) (t : ℕ) :
    (law P ν).map (fun η => η t) = ProbabilityMeasure.toMeasure ((evolve P)^[t] ν) := by
  induction t with
  | zero => rw [Function.iterate_zero_apply, initial]
  | succ t ih =>
    let U := fun e : ℕ → Draw S => run e t
    let V := fun e : ℕ → Draw S => (e (t+1)).2
    have hu : Measurable U := (measurable_pi_apply _).comp measurable_run
    have hv : Measurable V := measurable_snd.comp (measurable_pi_apply _)
    have he : IndepFun U V (seeds P ν) := by
      apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
      intro A B hA hB
      have hp : MeasurableSet[past (t+1)] ((fun η : History ℤ S => η t) ⁻¹' A) := by
        apply measurableSet_past_of_dependsBefore (measurable_pi_apply _ hA)
        intro η η' h hη
        change η' t ∈ A
        rw [← h t (by omega)]
        exact hη
      obtain ⟨D, hD, h⟩ := pullback hp
      change U ⁻¹' A = _ at h
      rw [h]
      have hh := (fresh P (ν : Measure (ℤ → S)) t).measure_inter_preimage_eq_mul D B hD hB
      exact hh
    have he' := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).mp he
    have hrow : (seeds P ν).map V = rowLaw P := by
      change (seeds P ν).map (Prod.snd ∘ fun e : ℕ → Draw S => e (t+1)) = _
      rw [← Measure.map_map measurable_snd (measurable_pi_apply _), seeds_map]
      exact Measure.snd_prod
    unfold law at ih ⊢
    rw [Measure.map_map (measurable_pi_apply _) measurable_run] at ih ⊢
    change (seeds P ν).map U = _ at ih
    rw [Function.iterate_succ_apply', evolve_coe, ← ih, ← hrow, ← he',
      Measure.map_map measurable_tick (hu.prodMk hv)]
    rfl

section Topology

variable [TopologicalSpace S] [DiscreteTopology S]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem continuous_tick : Continuous (tick (S := S)) := by
  refine continuous_pi fun x => ?_
  have h (y) : Continuous (fun d : Draw S => d.1 y) := (continuous_apply y).comp continuous_fst
  have g : Continuous (fun d : Draw S => d.2 x) := (continuous_apply x).comp continuous_snd
  exact (continuous_of_discreteTopology (f := fun p : Table S × (S × S × S) => p.1 p.2)).comp
    (g.prodMk ((h (x-1)).prodMk ((h x).prodMk (h (x+1)))))

variable [BorelSpace S]

omit [MeasurableSingletonClass S] in
theorem continuous_evolve : Continuous (evolve P) :=
  (ProbabilityMeasure.continuous_map continuous_tick).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const))

end Topology

section Average

variable {X : Type*} [MeasurableSpace X]

def avg (u : ℕ → ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨((n : ℝ≥0∞)+1)⁻¹ • ∑ i ∈ Finset.range (n+1), (u i : Measure X), by
    constructor
    simp only [smul_apply, smul_eq_mul, sum_apply, measure_univ,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    exact ENNReal.inv_mul_cancel (by simp) (by finiteness)⟩

theorem avg_apply (u : ℕ → ProbabilityMeasure X) (n : ℕ) (B : Set X) :
    (avg u n : Measure X) B =
      ((n : ℝ≥0∞)+1)⁻¹ * ∑ i ∈ Finset.range (n+1), (u i : Measure X) B := by
  simp only [avg, ProbabilityMeasure.coe_mk, smul_apply, smul_eq_mul, sum_apply]

theorem evolve_avg (u : ℕ → State S) (n : ℕ) :
    evolve P (avg u n) = avg (fun i => evolve P (u i)) n := by
  apply ProbabilityMeasure.toMeasure_injective
  have hprod : (∑ i ∈ Finset.range (n+1), (u i : Measure (ℤ → S))).prod (rowLaw P) =
      ∑ i ∈ Finset.range (n+1), (u i : Measure (ℤ → S)).prod (rowLaw P) := by
    ext B hB
    rw [Measure.prod_apply hB, lintegral_finsetSum_measure, sum_apply]
    exact Finset.sum_congr rfl fun i _ => (Measure.prod_apply hB).symm
  rw [evolve_coe]
  simp only [evolve_coe, avg, ProbabilityMeasure.coe_mk, Measure.prod_smul_left, hprod,
    Measure.map_smul _ measurable_tick.aemeasurable,
    Measure.map_finset_sum measurable_tick.aemeasurable]

theorem iterate_avg (u : ℕ → State S) (n k : ℕ) :
    (evolve P)^[k] (avg u n) = avg (fun i => (evolve P)^[k] (u i)) n := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, evolve_avg]

end Average

section Cesaro

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  (u : ℕ → ProbabilityMeasure X)

theorem avg_integral (n : ℕ) (g : BoundedContinuousFunction X ℝ) :
    (∫ x, g x ∂(avg u n : Measure X)) =
      (1 / ((n : ℝ)+1)) * ∑ i ∈ Finset.range (n+1), ∫ x, g x ∂(u i : Measure X) := by
  simp only [avg, ProbabilityMeasure.coe_mk, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, one_div]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_natCast,
    ENNReal.toReal_one, integral_finsetSum_measure (fun i _ => g.integrable (u i : Measure X))]

theorem shift_dist (n : ℕ) (g : BoundedContinuousFunction X ℝ) :
    dist (∫ x, g x ∂(avg u n : Measure X))
      (∫ x, g x ∂(avg (fun i => u (i+1)) n : Measure X)) ≤
        (1 / ((n : ℝ)+1)) * (2 * ‖g‖) := by
  let a := fun i => ∫ x, g x ∂(u i : Measure X)
  have hb (i : ℕ) : ‖a i‖ ≤ ‖g‖ := by
    simpa using norm_integral_le_of_norm_le_const (μ := (u i : Measure X))
      (ae_of_all _ g.norm_coe_le_norm)
  rw [avg_integral, avg_integral, dist_eq_norm, ← mul_sub, norm_mul, Real.norm_of_nonneg
    (by positivity : (0 : ℝ) ≤ 1 / (n+1))]
  have he : (∑ i ∈ Finset.range (n+1), a i) - (∑ i ∈ Finset.range (n+1), a (i+1)) =
      a 0 - a (n+1) := by
    rw [Finset.sum_range_succ' a, Finset.sum_range_succ (fun i => a (i+1))]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (by linarith [hb 0, hb (n+1)])) (by positivity)

theorem avg_tendsto_shift {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : ProbabilityMeasure X}
    (h : Tendsto (avg u ∘ φ) atTop (𝓝 ν)) :
    Tendsto (avg (fun i => u (i+1)) ∘ φ) atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h g).congr_dist ?_
  have ht : Tendsto (fun n => 1 / ((φ n : ℝ)+1) * (2 * ‖g‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      hφ.tendsto_atTop).mul_const (2 * ‖g‖)
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => shift_dist u (φ n) g) ht

end Cesaro

theorem avg_le {X : Type*} [MeasurableSpace X] {u : ℕ → ProbabilityMeasure X}
    {B : Set X} {a : ℝ≥0∞} (h : ∀ i, (u i : Measure X) B ≤ a) (n : ℕ) :
    (avg u n : Measure X) B ≤ a := by
  rw [avg_apply]
  calc _ ≤ ((n : ℝ≥0∞)+1)⁻¹ * ∑ _ ∈ Finset.range (n+1), a := by
          gcongr with i
          exact h i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by finiteness), one_mul]

variable [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]

/-- Select a law of period dividing `k`, keeping every clopen bound valid along
each residue class of the original orbit. -/
theorem periodic_limit (ν : State S) (k : ℕ) :
    ∃ π : State S, (evolve P)^[k] π = π ∧
      ∀ (j : ℕ) (B : Set (ℤ → S)), IsClopen B → ∀ a : ℝ≥0∞,
        (∀ i : ℕ, ((evolve P)^[k*i+j] ν : Measure (ℤ → S)) B ≤ a) →
          ((evolve P)^[j] π : Measure (ℤ → S)) B ≤ a := by
  let u := fun i : ℕ => (evolve P)^[k*i] ν
  obtain ⟨π, _, φ, hφ, hπ⟩ := isCompact_univ.tendsto_subseq
    (x := avg u) (fun n => Set.mem_univ _)
  have ht (j : ℕ) := ((continuous_evolve P).iterate j).continuousAt.tendsto.comp hπ
  refine ⟨π, ?_, ?_⟩
  · have he : (evolve P)^[k] ∘ (avg u ∘ φ) = avg (fun i => u (i+1)) ∘ φ := by
      ext1 n
      simp only [Function.comp_apply, iterate_avg]
      congr 2
      funext i
      simp only [u, Nat.mul_succ, add_comm (k*i) k, Function.iterate_add_apply]
    have h := ht k
    rw [he] at h
    exact tendsto_nhds_unique h (avg_tendsto_shift u hφ hπ)
  · intro j B hB a h
    have hp := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto (ht j) hB
    have hc := (ENNReal.continuous_coe.tendsto _).comp hp
    simp only [Function.comp_apply, ProbabilityMeasure.coeFn_def,
      ENNReal.coe_toNNReal (measure_ne_top _ _)] at hc
    refine le_of_tendsto hc (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, iterate_avg]
    rw [ENNReal.coe_toNNReal (measure_ne_top _ _)]
    apply avg_le
    intro i
    simpa only [u, add_comm (k*i) j, Function.iterate_add_apply] using h i

/-- Every finite-alphabet nearest-neighbour PCA has an invariant probability
law on the full infinite configuration space. -/
theorem invariant_exists (ν : State S) : ∃ π : State S, evolve P π = π := by
  obtain ⟨π, hπ, _⟩ := periodic_limit P ν 1
  exact ⟨π, hπ⟩

/-- Bad local readings are clopen in the product of discrete alphabets. -/
def wrong (F : S → Bool) (x : ℤ) (b : Bool) : Set (ℤ → S) := {s | F (s x) ≠ b}

omit [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S] [BorelSpace S] in
theorem wrong_clopen (F : S → Bool) (x : ℤ) (b : Bool) : IsClopen (wrong F x b) :=
  (isClopen_discrete {s | F s ≠ b}).preimage (continuous_apply x)

omit [MeasurableSingletonClass S] [Fintype S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
theorem separated {F : S → Bool} {x : ℤ} {b c : Bool} (hne : b ≠ c)
    {μ ν : State S} {a : ℝ≥0∞} (ha : a + a < 1)
    (hb : (μ : Measure (ℤ → S)) (wrong F x b) ≤ a)
    (hc : (ν : Measure (ℤ → S)) (wrong F x c) ≤ a) : μ ≠ ν := by
  rintro rfl
  have hu : wrong F x b ∪ wrong F x c = Set.univ := by
    apply Set.eq_univ_of_forall
    intro s
    by_cases h : F (s x) = b
    · exact Or.inr (show F (s x) ≠ c from h.symm ▸ hne)
    · exact Or.inl h
  have hh := (measure_union_le (μ := (μ : Measure (ℤ → S))) _ _).trans (add_le_add hb hc)
  rw [hu, measure_univ] at hh
  exact ha.not_ge hh

theorem marginal_wrong (ν : State S) (F : S → Bool) (t : ℕ) (x : ℤ) (b : Bool) :
    ((evolve P)^[t] ν : Measure (ℤ → S)) (wrong F x b) =
      law P ν {η | F (η t x) ≠ b} := by
  rw [← marginal, Measure.map_apply (measurable_pi_apply t) (wrong_clopen F x b).isOpen.measurableSet]
  rfl

end Gacs.PCA

namespace Gacs

open PCA

theorem RemembersV1.two_invariant {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S]
    {f : Rule S} {F : S → Bool} (hr : RemembersV1 f F) :
    ∃ (P : TransitionMatrix S) (π : Bool → State S), Noisy P ∧
      π false ≠ π true ∧ (∀ b, evolve P (π b) = π b) ∧
      ∀ b x, (π b : Measure (ℤ → S)) (wrong F x b) ≤ 1 - 2 / 3 := by
  obtain ⟨ε, hε, h⟩ := hr
  choose ξ hξ using h
  let : Nonempty S := ⟨ξ false 0⟩
  obtain ⟨P, hn, herr⟩ := exists_noisy f hε
  let ν : Bool → State S := fun b => ⟨Measure.dirac (ξ b), inferInstance⟩
  choose π hπ hkeep using fun b => periodic_limit P (ν b) 1
  have he (b x) : (π b : Measure (ℤ → S)) (wrong F x b) ≤ 1 - 2 / 3 := by
    refine hkeep b 0 _ (wrong_clopen F x b) _ fun i => ?_
    rw [marginal_wrong]
    let t := 1*i+0
    have hc : MeasurableSet {η : History ℤ S | F (η t x) = b} :=
      ((measurable_of_countable F).comp (measurable_coord t x)) (measurableSet_singleton _)
    change law P (Measure.dirac (ξ b)) {η | F (η t x) = b}ᶜ ≤ _
    rw [prob_compl_eq_one_sub hc]
    exact tsub_le_tsub_left (hξ b _ inferInstance (perturbation _ _ herr) (starts _ _) x t).le 1
  refine ⟨P, π, hn, separated Bool.false_ne_true ?_ (he false 0) (he true 0), hπ, he⟩
  have hlt : (2 : ℝ≥0∞) / 3 ≤ 1 := by
    rw [ENNReal.div_le_iff (by norm_num) (by finiteness)]
    norm_num
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_sub_of_le hlt (by finiteness)]
  norm_num

/-- The invariant-measure version of the conclusion about positive rates. -/
theorem Gacs1986Theorem.two_invariant (h : Gacs1986Theorem) :
    ∃ (n : ℕ) (P : TransitionMatrix (Fin n)) (μ ν : State (Fin n)),
      Noisy P ∧ μ ≠ ν ∧ evolve P μ = μ ∧ evolve P ν = ν := by
  obtain ⟨n, _, _, hr⟩ := h.remembers.toV1
  obtain ⟨P, π, hn, hne, hi, _⟩ := hr.two_invariant
  exact ⟨n, P, π false, π true, hn, hne, hi _, hi _⟩

/-- A noisy PCA with a fixed local reading for every prescribed cyclic word.
The physical period consists of two updates. For a single marker the
stationary cycle has least period exactly `p` in physical periods. -/
theorem Gacs1986Theorem.periodic_laws (h : Gacs1986Theorem) (p : ℕ) [NeZero p] :
    ∃ (n : ℕ) (P : TransitionMatrix (Fin n)) (D : Fin n → Bool)
      (π : (ZMod p → Bool) → State (Fin n)),
      Noisy P ∧ (∀ w, (evolve P)^[2*p] (π w) = π w) ∧
      (∀ w (j : ℕ) x, ((evolve P)^[2*j] (π w) : Measure (ℤ → Fin n)) (wrong D x (w (-j))) ≤
        ENNReal.ofReal (1/4)) ∧
      ∃ w, ∀ j : ℕ, (evolve P)^[2*j] (π w) = π w ↔ p ∣ j := by
  obtain ⟨n, f, D, ξ, hξ⟩ := Registers.clocks_of_gacs1986 h p
  obtain ⟨ρ, hρ, hr⟩ := hξ (1/4) (by norm_num)
  let : Nonempty (Fin n) := ⟨ξ (fun _ => false) 0⟩
  obtain ⟨P, hn, herr⟩ := exists_noisy f hρ
  let ν : (ZMod p → Bool) → State (Fin n) := fun w => ⟨Measure.dirac (ξ w), inferInstance⟩
  choose π hπ hkeep using fun w => periodic_limit P (ν w) (2*p)
  have hread (w : ZMod p → Bool) (j : ℕ) (x : ℤ) :
      ((evolve P)^[2*j] (π w) : Measure (ℤ → Fin n)) (wrong D x (w (-j))) ≤
        ENNReal.ofReal (1/4) := by
    refine hkeep w (2*j) _ (wrong_clopen D x _) _ fun i => ?_
    rw [marginal_wrong, mul_assoc, ← mul_add]
    have hobs := hr w _ inferInstance (starts P (ξ w))
      (perturbation P (Measure.dirac (ξ w)) herr).toV2.productBounded (p*i+j) x
    simpa only [ν, ProbabilityMeasure.coe_mk, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, zero_add] using hobs
  refine ⟨n, P, D, π, hn, hπ, hread, ?_⟩
  let w : ZMod p → Bool := fun i => decide (i = 0)
  refine ⟨w, fun j => ⟨?_, ?_⟩⟩
  · intro he
    by_contra hnd
    have hb : w (-j) ≠ w (-((0 : ℕ) : ZMod p)) := by
      have hj : (j : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff j p).mp hnd
      simp [w, hj]
    refine separated hb ?_ (hread w j 0) (hread w 0 0) he
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  · rintro ⟨k, rfl⟩
    rw [← mul_assoc, Function.iterate_mul]
    exact Function.iterate_fixed (hπ _) k

end Gacs
