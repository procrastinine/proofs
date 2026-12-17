import Kpz.ModeExclusion.Orthogonal

/-!
# A stationary spin field on its probability space

The time shift acts by composition on square-integrable random
variables. The block field identities follow from pair stationarity
and joint Gaussianity at one time.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


structure StationaryBlock (μ : Measure Ω) (Z : Process Ω) (r : ℝ≥0) where
  shift : ℝ → Ω → Ω
  preserves : ∀ t, MeasurePreserving (shift t) μ μ
  acts : ∀ t, 0 ≤ t → ∀ x, Z t x =ᵐ[μ] Z 0 x ∘ shift t
  pair : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x y,
    IdentDistrib (fun ω => (Z (s+t) x ω, Z s y ω)) (fun ω => (Z t (x-y) ω,Z 0 0 ω)) μ μ
  static : WhiteNoise μ (Z 0) r
  gaussian : ∀ x a : ℝ, ∃ b : ℝ≥0, HasLaw (a • Z 0 0 + Z 0 x) (gaussianReal 0 b) μ

namespace StationaryBlock

variable {Z : Process Ω} (h : StationaryBlock μ Z r)

def evolution (h : StationaryBlock μ Z r) (t : ℝ) : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ (h.shift t) (h.preserves t)

include h

omit [IsProbabilityMeasure μ] in
lemma marginal {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : HasLaw (Z t x) (gaussianReal 0 r) μ :=
  ((h.static.marginal x).comp (h.preserves t).hasLaw).congr (h.acts t ht x)

omit [IsProbabilityMeasure μ] in
lemma evolves {p : ℝ → ℝ} {A : Lp ℝ 2 μ} {t x : ℝ} (ht : 0 ≤ t)
    (he : ∀ᵐ ω ∂μ, A ω = p (Z 0 x ω)) :
    ∀ᵐ ω ∂μ, h.evolution t A ω = p (Z t x ω) := by
  filter_upwards [h.acts t ht x,Lp.coeFn_compMeasurePreserving A (h.preserves t),
    (h.preserves t).quasiMeasurePreserving.ae he] with ω e e' e''
  exact e'.trans (e''.trans (congrArg p e.symm))

omit [IsProbabilityMeasure μ] in
lemma product {p q : ℝ → ℝ} {A B : Lp ℝ 2 μ} {s t x y : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : ∀ᵐ ω ∂μ, A ω = p (Z 0 x ω)) (hb : ∀ᵐ ω ∂μ, B ω = q (Z 0 y ω)) :
    ⟪h.evolution t A,h.evolution s B⟫ = ∫ ω, p (Z t x ω)*q (Z s y ω) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.evolves ht ha,h.evolves hs hb] with ω e e'
  rw [e,e',Real.inner_apply]

omit [IsProbabilityMeasure μ] in
lemma homogeneous {p q : ℝ → ℝ} {A B : ℝ → Lp ℝ 2 μ} (hp : Measurable p)
    (hq : Measurable q)
    (ha : ∀ x, ∀ᵐ ω ∂μ, A x ω = p (Z 0 x ω)) (hb : ∀ y, ∀ᵐ ω ∂μ, B y ω = q (Z 0 y ω)) :
    Homogeneous h.evolution A B := by
  intro s t hs ht x y
  rw [correlation,h.product hs (add_nonneg hs ht) (ha x) (hb y),
    h.product le_rfl ht (ha (x-y)) (hb 0)]
  exact ((h.pair s t hs ht x y).comp
    (show Measurable (fun z : ℝ × ℝ => p z.1 * q z.2) by fun_prop)).integral_eq

lemma first (x : ℝ) : ∀ᵐ ω ∂μ, h.static.triple.Z x ω = id (Z 0 x ω) :=
  (Normal.first_lp (h.static.marginal x)).coeFn_toLp

lemma second (x : ℝ) : ∀ᵐ ω ∂μ, h.static.triple.Q x ω = square r (Z 0 x ω) :=
  (Normal.square_lp (h.static.marginal x)).coeFn_toLp

lemma third (x : ℝ) : ∀ᵐ ω ∂μ, h.static.triple.U x ω = cubic r (Z 0 x ω) :=
  (Normal.cubic_lp (h.static.marginal x)).coeFn_toLp

lemma block_field : BlockField h.evolution h.static.triple (statistic μ (change Z)) := by
  have hp : Measurable (square r) := by unfold square; fun_prop
  have hu : Measurable (cubic r) := by unfold cubic; fun_prop
  refine ⟨h.homogeneous measurable_id measurable_id h.first h.first,
    h.homogeneous hp hp h.second h.second,h.homogeneous measurable_id hu h.first h.third,
    h.homogeneous hu measurable_id h.third h.first,h.static.orthogonal h.gaussian,?_⟩
  intro t ht x
  rw [statistic,change,Normal.change_cumulant (h.marginal ht.le x) (h.static.marginal 0)]
  simp only [correlation,h.product le_rfl ht.le (h.second x) (h.second 0),
    h.product le_rfl ht.le (h.first x) (h.third 0),h.product le_rfl ht.le (h.third x) (h.first 0),
    h.product le_rfl ht.le (h.first x) (h.first 0),id]
  ring

end StationaryBlock
end Kpz.ModeExclusion
