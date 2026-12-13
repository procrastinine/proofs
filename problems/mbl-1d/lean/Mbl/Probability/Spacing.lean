module

public import Mbl.Probability.Features
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# A probability bound on the smallest gap of a random matrix

The random directions need only span the rank-one tests of one orthonormal
basis, up to scalar matrices. More generally a finite Parseval frame suffices.
The Hamiltonian may have an arbitrary fixed interaction. The bound is uniform
in that interaction and permits correlated random coefficients.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Mbl.Probability

variable {ι I σ : Type*} [Fintype ι] [Fintype I] [Fintype σ]

/-- The spectral theorem provides an eigenvector indexed with multiplicity. -/
def spectralState [DecidableEq ι] {A : Matrix ι ι ℂ} (h : A.IsHermitian) (i : ι) :
    State A where
  energy := h.eigenvalues i
  vec := (h.eigenvectorBasis i).ofLp
  unit := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact h.eigenvectorBasis.inner_eq_one i
  eigen := by rw [Complex.coe_smul]; exact h.mulVec_eigenvectorBasis i

/-- Two orthogonal states have energies within δ. This includes degeneracies. -/
def SmallGap (A : Matrix ι ι ℂ) (δ : ℝ) : Prop :=
  ∃ p z : State A, |p.energy - z.energy| ≤ δ ∧ star p.vec ⬝ᵥ z.vec = 0

/-- The event with the usual eigenvalue list is covered, including at ties. -/
lemma smallGap_of_eigenvalues [DecidableEq ι] {A : Matrix ι ι ℂ} (h : A.IsHermitian)
    {i j : ι} (hij : i ≠ j) {δ : ℝ} (hg : |h.eigenvalues i - h.eigenvalues j| ≤ δ) :
    SmallGap A δ := by
  refine ⟨spectralState h i, spectralState h j, hg, ?_⟩
  dsimp only [spectralState]
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  exact h.eigenvectorBasis.inner_eq_zero hij

lemma measurableSet_smallGap {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [T2Space X] [OpensMeasurableSpace X] [SigmaCompactSpace X]
    {H : X → Matrix ι ι ℂ} (hH : Continuous H) (δ : ℝ) :
    MeasurableSet {x | SmallGap (H x) δ} := by
  have eq : {x | SmallGap (H x) δ} = {x | Visible (H x) 0 δ 0} := by
    ext x
    simp [SmallGap, Visible]
  rw [eq]
  exact measurableSet_visible hH continuous_const _ _

/-- Each rank-one test has an expansion, modulo a scalar matrix, whose
coefficient sum is bounded by K. The amplitudes need preserve the sum of
squared norms only on normalized vectors. -/
def Resolves (B : I → Matrix ι ι ℂ) (f : σ → (ι → ℂ) → ℂ) (K : ℝ) : Prop :=
  MeasuredBy B f K

/-- For complex-valued amplitudes the one-dimensional subspace at each
outcome is the entire outcome space. -/
lemma Resolves.captured {B : I → Matrix ι ι ℂ} {f : σ → (ι → ℂ) → ℂ} {K : ℝ}
    (hB : Resolves B f K) {x y : ι → ℂ} (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) : Captured f x y 1 := by
  refine MeasuredBy.captured_of_approximation hB hx hy
    (z := fun _ => 1) (fun _ => norm_one) (fun b => f b x) (fun b => f b y) ?_
  simp

/-- Either the two diagonal distributions differ or the two states have a
transition in at least one of the tested directions. -/
theorem Resolves.visible {B : I → Matrix ι ι ℂ} {f : σ → (ι → ℂ) → ℂ} {K : ℝ}
    (hB : Resolves B f K) {H : Matrix ι ι ℂ} {δ η : ℝ} (hg : SmallGap H δ)
    (hη : 0 < η) (hk : Fintype.card σ * (3 * (K * η)) < (2 : ℝ)) :
    ∃ i, Visible H (B i) δ η := by
  obtain ⟨p, z, hd, ho⟩ := hg
  exact MeasuredBy.visible hB hd ho (hB.captured p.unit z.unit) hη (by simpa using hk)

/-- A close pair detectable by some measurement with a specified number
of outcomes and expansion cost. Both the measurement and the approximating
one-dimensional subspaces can depend on the sample and on the pair. -/
def CapturedGap (σ E : Type*) [Fintype σ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : Matrix ι ι ℂ) (B : I → Matrix ι ι ℂ) (δ K ξ : ℝ) : Prop :=
  ∃ p q : State H, |p.energy - q.energy| ≤ δ ∧ star p.vec ⬝ᵥ q.vec = 0 ∧
    ∃ f : σ → (ι → ℂ) → E, MeasuredBy B f K ∧ Captured f p.vec q.vec ξ

variable [DecidableEq I] {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
variable {q : ℝ → ℝ≥0∞} {τ : Type*} [Fintype τ]

/-- Each coordinate section admits a divided-difference expansion of size
at most the cardinality of τ. Both the expansion and its scalar functions
may depend on all remaining coordinates. -/
structure Ensemble (I ι τ : Type*) [DecidableEq I] [Fintype τ] where
  H : (I → ℝ) → Matrix ι ι ℂ
  B : (I → ℝ) → I → Matrix ι ι ℂ
  continuous : Continuous H
  continuous_dir : ∀ i, Continuous fun x => B x i
  slices : ∀ i x, ∃ (w : ℝ → τ → ℂ) (P : Pencil ι w),
    ∀ s, H (Function.update x i s) = P.H s ∧ B (Function.update x i s) i = P.slope s

namespace Ensemble

variable (M : Ensemble I ι τ)

/-- In a possibly correlated sample, the probability of one visible near
pair anywhere in the spectrum. -/
theorem visible_measure (hμ : ∀ i, ConditionalBound μ i q)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | ∃ i, Visible (M.H x) (M.B x i) δ η} ≤
      (Fintype.card I : ℝ≥0∞) *
        (2 * (Fintype.card τ : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞) ^ 2 * q (8 * δ / η)) := by
  have h (i : I) : μ {x | Visible (M.H x) (M.B x i) δ η} ≤
      2 * (Fintype.card τ : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞) ^ 2 * q (8 * δ / η) := by
    apply (hμ i).section_bound (measurableSet_visible M.continuous (M.continuous_dir i) δ η)
    intro x ν hν
    obtain ⟨w, P, hs⟩ := M.slices i x
    rw [mul_assoc 2, sq]
    refine le_trans (measure_mono ?_) (P.exceptional_measure P hν hδ hη)
    intro s h
    apply visible_subset P δ η
    change Visible (M.H (Function.update x i s)) (M.B (Function.update x i s) i) δ η at h
    rw [(hs s).1, (hs s).2] at h
    exact h
  rw [Set.ofPred_exists]
  refine (measure_iUnion_fintype_le μ _).trans ?_
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => h i

/-- A probability bound that depends on the number of outcomes but is
independent of the dimension of each outcome space. The set on the left
can be measured by outer probability. -/
theorem captured_measure (σ E : Type*) [Fintype σ] [Nonempty σ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {K ξ : ℝ} (hK : 0 < K) (hξ : 0 < ξ)
    (hμ : ∀ i, ConditionalBound μ i q) {δ : ℝ} (hδ : 0 < δ) :
    μ {x | CapturedGap σ E (M.H x) (M.B x) δ K ξ} ≤
      (Fintype.card I : ℝ≥0∞) *
        (2 * (Fintype.card τ : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞) ^ 2 *
          q (16 * Fintype.card σ * K * δ / ξ)) := by
  let η := ξ / (2 * Fintype.card σ * K : ℝ)
  have hσ : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hη : 0 < η := by unfold η; positivity
  have hk : Fintype.card σ * (3 * (K * η)) < 2 * ξ := by
    unfold η
    field_simp
    norm_num
  rw [show 16 * Fintype.card σ * K * δ / ξ = 8 * δ / η by unfold η; field_simp; ring]
  refine le_trans (measure_mono ?_) (M.visible_measure hμ hδ hη)
  rintro x ⟨p, r, hg, ho, f, hf, hc⟩
  exact hf.visible hg ho hc hη hk

/-- Limited attraction at any fixed size under a quantitative rank-one
spanning condition. The power of δ in the interval law is unchanged.
A change of frame from sample to sample is allowed. -/
theorem smallGap_measure [Nonempty σ] {K : ℝ} (hK : 0 < K)
    (hμ : ∀ i, ConditionalBound μ i q)
    (hframe : ∀ x, ∃ f : σ → (ι → ℂ) → ℂ, Resolves (M.B x) f K)
    {δ : ℝ} (hδ : 0 < δ) :
    μ {x | SmallGap (M.H x) δ} ≤
      (Fintype.card I : ℝ≥0∞) *
        (2 * (Fintype.card τ : ℝ≥0∞) * (Fintype.card ι : ℝ≥0∞) ^ 2 *
          q (16 * Fintype.card σ * K * δ)) := by
  rw [← div_one (16 * Fintype.card σ * K * δ)]
  refine le_trans (measure_mono ?_) (M.captured_measure σ ℂ hK one_pos hμ hδ)
  rintro x ⟨p, r, hg, ho⟩
  obtain ⟨f, h⟩ := hframe x
  exact ⟨p, r, hg, ho, f, h, h.captured p.unit r.unit⟩

end Ensemble

/-- A finite family of perturbation directions, with a fixed
background matrix. The random coefficients themselves may be dependent. -/
def hamiltonian (A : Matrix ι ι ℂ) (T : I → Matrix ι ι ℂ) (x : I → ℝ) :=
  A + ∑ i, (x i : ℂ) • T i

omit [Fintype ι] [DecidableEq I] in
lemma hamiltonian_hermitian {A : Matrix ι ι ℂ} {T : I → Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hT : ∀ i, (T i).IsHermitian) (x : I → ℝ) :
    (hamiltonian A T x).IsHermitian := by
  apply hA.add
  rw [IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun i _ => ((hT i).smul (k := (x i : ℂ))
    (by simp [IsSelfAdjoint])).eq

omit [Fintype ι] in
lemma hamiltonian_line (A : Matrix ι ι ℂ) (T : I → Matrix ι ι ℂ) (x : I → ℝ)
    (i : I) (t : ℝ) :
    hamiltonian A T (Function.update x i t) =
      hamiltonian A T (Function.update x i 0) + (t : ℂ) • T i := by
  have he (b : ℝ) :
      hamiltonian A T (Function.update x i b) =
        A + ((b : ℂ) • T i + ∑ j ∈ univ.erase i, (x j : ℂ) • T j) := by
    rw [hamiltonian, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he t, he 0, Complex.ofReal_zero, zero_smul, zero_add]
  abel

/-- The affine model has a divided-difference expansion of size one. -/
def affineEnsemble (A : Matrix ι ι ℂ) (T : I → Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hT : ∀ i, (T i).IsHermitian) : Ensemble I ι Unit where
  H := hamiltonian A T
  B _ := T
  continuous := by unfold hamiltonian; fun_prop
  continuous_dir _ := continuous_const
  slices i x := by
    let P := Pencil.affine _ _ (hamiltonian_hermitian hA hT (Function.update x i 0)) (hT i)
    exact ⟨_, P, fun s => ⟨hamiltonian_line A T x i s, (Pencil.affine_slope _ _ _ _ s).symm⟩⟩

/-- For an arbitrary Hermitian background, bounding each one-field interval
probability at length 16 times the frame size, the coefficient cost and δ
controls the probability of any two eigenvalues being within δ. -/
theorem affine_smallGap_measure [Nonempty σ]
    {A : Matrix ι ι ℂ} {T : I → Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hT : ∀ i, (T i).IsHermitian)
    {f : σ → (ι → ℂ) → ℂ} {K : ℝ} (hK : 0 < K) (hspan : Resolves T f K)
    (hμ : ∀ i, ConditionalBound μ i q) {δ : ℝ} (hδ : 0 < δ) :
    μ {x | SmallGap (hamiltonian A T x) δ} ≤
      (Fintype.card I : ℝ≥0∞) *
        (2 * (Fintype.card ι : ℝ≥0∞) ^ 2 * q (16 * Fintype.card σ * K * δ)) := by
  have h := (affineEnsemble A T hA hT).smallGap_measure hK hμ (fun _ => ⟨f, hspan⟩) hδ
  simpa only [affineEnsemble, Fintype.card_unit, Nat.cast_one, mul_one] using h

end Mbl.Probability

