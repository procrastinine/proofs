module

public import Monitored.Average

/-!
# A bound uniform in all the tensors between filters

A measured gate on a pair of d-dimensional sites supplies a square
submatrix of size d. Its normalization cancels from the moment ratio.
A new independent filter contracts the ratio by d/(d+1) even if
an arbitrary deterministic matrix follows it.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Monitored

variable {D N Ω Λ : Type*} [LinearOrder D] [Fintype D]

def loss (D : Type*) [Fintype D] : ℝ :=
  (Fintype.card D : ℝ) / (Fintype.card D + 1)

omit [LinearOrder D] in
theorem loss_pos [Nonempty D] : 0 < loss D := by unfold loss; positivity

omit [LinearOrder D] in
theorem loss_lt_one : loss D < 1 := by
  unfold loss
  rw [div_lt_one (by positivity)]
  linarith

theorem wedge_continuous {I J : Type*} [LinearOrder I] [LinearOrder J] :
    Continuous (wedge (I := I) (J := J)) := by
  apply continuous_matrix
  intro i j
  simp only [wedge, Matrix.of_apply]
  fun_prop

variable [MeasurableSpace Λ] [MeasurableSpace Ω]

/-- The first and second exterior-power entry moments sufficient for
one step. -/
structure FilterMoments (ν : Measure Λ) (T : Λ → Matrix D D ℂ) : Prop where
  first : Isotropic ν T ((Fintype.card D : ℝ) ^ 2)⁻¹
  second : Isotropic ν (fun y => wedge (T y)) (((Fintype.card D : ℝ) ^ 2)⁻¹ *
      loss D / Fintype.card (Pair D))

theorem FilterMoments.transpose {ν : Measure Λ} {T : Λ → Matrix D D ℂ}
    (h : FilterMoments ν T) : FilterMoments ν (fun x => (T x).transpose) := by
  refine ⟨h.first.transpose, ?_⟩
  simp only [wedge_transpose]
  exact h.second.transpose

variable [Nontrivial D]

theorem pairs_pos : (0 : ℝ) < Fintype.card (Pair D) := by
  have h : (1 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.one_lt_card
  have hp := twice_card_pair (I := D)
  nlinarith

theorem measured_moments [LinearOrder N] [Fintype N]
    (hN : Fintype.card N = Fintype.card D ^ 2) (p q : D ↪o N)
    {ν : Measure (Gate N)} (hg : GateMoments ν) : FilterMoments ν (filterGate p q) := by
  constructor
  · simpa [hN] using filterGate_first p q hg
  · have hn : (Fintype.card N : ℝ) = (Fintype.card D : ℝ)^2 := by exact_mod_cast hN
    have he : (Fintype.card (Pair N) : ℝ)⁻¹ =
        ((Fintype.card D : ℝ)^2)⁻¹ * loss D / Fintype.card (Pair D) := by
      have hd := twice_card_pair (I := D)
      have hn' := twice_card_pair (I := N)
      rw [hn] at hn'
      have hd' : (1 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.one_lt_card
      have hp : (0 : ℝ) < Fintype.card (Pair N) := by
        have : (1 : ℝ) < (Fintype.card D : ℝ)^2 := by nlinarith
        nlinarith
      have := pairs_pos (D := D)
      unfold loss
      field_simp
      nlinarith only [hn', congrArg (· * ((Fintype.card D : ℝ) * (Fintype.card D + 1))) hd]
    rw [← he]
    exact filterGate_second p q hg

structure SeriesBound (μ : Measure Ω) (A : Ω → Matrix D D ℂ) (s : ℕ) : Prop where
  bound : (∫ x, mass (wedge (A x)) ∂μ) ≤
    Fintype.card (Pair D) * loss D ^ s * ((∫ x, mass (A x) ∂μ) / Fintype.card D) ^ 2

theorem series_const (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix D D ℂ) :
    SeriesBound μ (fun _ => A) 0 := by
  constructor
  simpa using wedge_mass_upper A

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]
  [TopologicalSpace Λ] [OpensMeasurableSpace Λ] [CompactSpace Λ]
  [SecondCountableTopology Ω] [SecondCountableTopology Λ]
  {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {A : Ω → Matrix D D ℂ} {T : Λ → Matrix D D ℂ} {s : ℕ}

theorem product_average {X : Type*} [DecidableEq X] [Fintype X] {v : ℝ}
    {A : Ω → Matrix X X ℂ} {T : Λ → Matrix X X ℂ} (hc : Continuous A) (ht : Continuous T)
    (h : Isotropic ν T v) (B : Matrix X X ℂ) :
    (∫ z, mass (A z.1 * T z.2 * B) ∂μ.prod ν) = v * (∫ x, mass (A x) ∂μ) * mass B := by
  have hct : Continuous (fun z : Ω × Λ => A z.1 * T z.2 * B) :=
    ((hc.comp continuous_fst).matrix_mul (ht.comp continuous_snd)).matrix_mul continuous_const
  rw [integral_prod (fun z : Ω × Λ => mass (A z.1 * T z.2 * B)) (integrable_compact (mass_continuous.comp hct))]
  simp_rw [h.sandwich ht, integral_mul_const, integral_const_mul]

theorem SeriesBound.extend (h : SeriesBound μ A s) (hc : Continuous A)
    (ht : Continuous T) (hm : FilterMoments ν T) (B : Matrix D D ℂ) :
    SeriesBound (μ.prod ν) (fun z => A z.1 * T z.2 * B) (s+1) := by
  constructor
  simp only [wedge_mul]
  rw [product_average (A := fun x => wedge (A x)) (T := fun x => wedge (T x))
    (wedge_continuous.comp hc) (wedge_continuous.comp ht) hm.second
    (wedge B), product_average hc ht hm.first]
  have hh := loss_pos (D := D)
  have hd := pairs_pos (D := D)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h.bound (by positivity))
    (wedge_mass_upper B) (mass_nonneg _) (by positivity)) ?_
  rw [pow_succ]
  apply le_of_eq
  field_simp
  ring

omit [SecondCountableTopology Ω] in
/-- A series of length s has a rank-one part and a residual whose
mean mass is at most (d/(d+1))^(s/2) times the original mean.
The squared form below includes the zero-mass case. -/
theorem SeriesBound.compressed (h : SeriesBound μ A s) (hc : Continuous A) :
    ∃ P : Ω → Matrix D D ℂ, Measurable P ∧ (∀ x, (P x).rank ≤ 1) ∧
      (∫ x, mass (P x) ∂μ) ≤ (∫ x, mass (A x) ∂μ) ∧
      (∫ x, mass (A x - P x) ∂μ)^2 ≤ loss D ^ s * (∫ x, mass (A x) ∂μ)^2 := by
  obtain ⟨P, hp, hg⟩ := compression_exists (I := D) (J := D)
  refine ⟨P ∘ A, hp.comp hc.measurable, fun x => (hg _).1, ?_, ?_⟩
  · exact integral_mono_of_nonneg (ae_of_all _ fun x => mass_nonneg _)
      (integrable_compact (mass_continuous.comp hc)) (ae_of_all _ fun x => (hg _).2.1)
  let f := fun x => mass (A x - P (A x))
  let m := ∫ x, f x ∂μ
  have hm : 0 ≤ m := integral_nonneg fun x => mass_nonneg _
  have hi : Integrable (fun x => mass (wedge (A x))) μ :=
    integrable_compact (mass_continuous.comp (wedge_continuous.comp hc))
  have hh : (∫ x, (2*m)*f x ∂μ) ≤ ∫ x, m^2 + 2 * mass (wedge (A x)) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x =>
      mul_nonneg (by positivity) (mass_nonneg _)) ((integrable_const _).add (hi.const_mul 2)) ?_
    refine ae_of_all μ fun x => ?_
    have he : f x ^ 2 ≤ 2 * mass (wedge (A x)) := (hg (A x)).2.2
    nlinarith [sq_nonneg (m - f x)]
  rw [integral_const_mul, integral_add (integrable_const _) (hi.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hh
  change 2 * m * m ≤ m^2 + 2 * _ at hh
  have hr : m^2 ≤ 2 * ∫ x, mass (wedge (A x)) ∂μ := by nlinarith
  refine hr.trans ((mul_le_mul_of_nonneg_left h.bound (by norm_num)).trans ?_)
  have hcard : 2 * (Fintype.card (Pair D) : ℝ) ≤ (Fintype.card D : ℝ)^2 := by
    rw [twice_card_pair]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card D)]
  rw [← mul_assoc, ← mul_assoc]
  have := loss_pos (D := D)
  apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (by positivity)) (sq_nonneg _)).trans
  apply le_of_eq
  field_simp

variable {ν' : Measure Λ} [IsProbabilityMeasure ν'] {U : Λ → Matrix D D ℂ}

/-- Mean squared amplitude for one linear observation after two
independent end filters. -/
def observed (μ : Measure Ω) (ν ν' : Measure Λ) (T U : Λ → Matrix D D ℂ)
    (R : Matrix D D ℂ) (P : Ω → Matrix D D ℂ) : ℝ :=
  ∫ x, ∫ y, ∫ z, Complex.normSq (readout R (T y * P x * U z)) ∂ν' ∂ν ∂μ

omit [Nontrivial D] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]
    [SecondCountableTopology Ω] [SecondCountableTopology Λ] [IsProbabilityMeasure μ] in
theorem observed_eq (ht : Continuous T) (hm : FilterMoments ν T)
    (hu : Continuous U) (hu' : FilterMoments ν' U)
    (R : Matrix D D ℂ) (P : Ω → Matrix D D ℂ) :
    observed μ ν ν' T U R P =
      (((Fintype.card D : ℝ)^2)⁻¹ * ((Fintype.card D : ℝ)^2)⁻¹ * mass R) *
        ∫ x, mass (P x) ∂μ := by
  unfold observed
  simp_rw [ends_average hm.first ht hu'.first hu, integral_const_mul]

omit [SecondCountableTopology Ω] [SecondCountableTopology Λ] in
theorem SeriesBound.substitution (h : SeriesBound μ A s) (hc : Continuous A)
    (ht : Continuous T) (hm : FilterMoments ν T)
    (hu : Continuous U) (hu' : FilterMoments ν' U) :
    ∃ P : Ω → Matrix D D ℂ, Measurable P ∧
      (∀ x y z, (T y * P x * U z).rank ≤ 1) ∧
      ∀ R, observed μ ν ν' T U R P ≤ observed μ ν ν' T U R A ∧
        (observed μ ν ν' T U R (fun x => A x - P x))^2 ≤
          loss D ^ s * (observed μ ν ν' T U R A)^2 := by
  obtain ⟨P, hp, hr, ha, he⟩ := h.compressed hc
  refine ⟨P, hp, fun x y z =>
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (hr x)), ?_⟩
  intro R
  have := mass_nonneg R
  simp only [observed_eq ht hm hu hu']
  constructor
  · exact mul_le_mul_of_nonneg_left ha (by positivity)
  · rw [mul_pow, mul_pow _ (∫ x, mass (A x) ∂μ), mul_left_comm (loss D ^ s)]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end Monitored
