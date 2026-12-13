module

public import Monitored.Compression
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Second moments of entries and minors

A diagonal sign change separates two distinct rows, both in the
defining representation of a unitary group and in its exterior square.
Permutations relate any two rows. Column orthogonality then fixes the
variance. Only invariance under left translation is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Monitored

variable {Ω I J : Type*} [MeasurableSpace Ω] [DecidableEq I] [DecidableEq J]

def Isotropic (μ : Measure Ω) (T : Ω → Matrix I J ℂ) (v : ℝ) : Prop :=
  ∀ i j k l, (∫ x, conj (T x i j) * T x k l ∂μ) =
    if i = k ∧ j = l then (v : ℂ) else 0

theorem Isotropic.submatrix {K L : Type*} [DecidableEq K] [DecidableEq L]
    {μ : Measure Ω} {T : Ω → Matrix I J ℂ} {v : ℝ} (h : Isotropic μ T v)
    (p : K ↪ I) (q : L ↪ J) :
    Isotropic μ (fun x => (T x).submatrix p q) v := by
  intro i j k l
  simpa [p.injective.eq_iff, q.injective.eq_iff] using h (p i) (q j) (p k) (q l)

theorem Isotropic.transpose {μ : Measure Ω} {T : Ω → Matrix I J ℂ} {v : ℝ}
    (h : Isotropic μ T v) : Isotropic μ (fun x => (T x).transpose) v := by
  intro i j k l
  simpa [and_comm] using h j i l k

section

variable [Group Ω] [MeasurableMul Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] (μ : Measure Ω) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
  [Fintype I]

theorem isotropic_of_symmetry (T : Ω → Matrix I J ℂ)
    (hc : ∀ i j, Continuous (fun x => T x i j))
    (hu : ∀ x, (T x).conjTranspose * T x = 1)
    (hs : ∀ i k, i ≠ k → ∃ g : Ω, ∀ x j l,
      conj (T (g * x) i j) * T (g * x) k l = -(conj (T x i j) * T x k l))
    (hp : ∀ i k, ∃ g : Ω, ∀ x j, T (g * x) i j = T x k j) :
    Isotropic μ T (Fintype.card I : ℝ)⁻¹ := by
  intro i j k l
  by_cases e : i = k
  · subst k
    have hsame (k : I) : (∫ x, conj (T x k j) * T x k l ∂μ) =
        ∫ x, conj (T x i j) * T x i l ∂μ := by
      obtain ⟨g, hg⟩ := hp k i
      rw [← integral_mul_left_eq_self (fun x => conj (T x k j) * T x k l) g]
      simp only [hg]
    have hsum : (∫ x, ∑ k, conj (T x k j) * T x k l ∂μ) =
        if j = l then (1 : ℂ) else 0 := by
      apply integral_eq_const
      refine ae_of_all μ fun x => ?_
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun m : Matrix J J ℂ => m j l) (hu x)
    rw [integral_finsetSum] at hsum
    · simp only [hsame, sum_const, card_univ, nsmul_eq_mul] at hsum
      have : Nonempty I := ⟨i⟩
      have hn : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      apply mul_left_cancel₀ hn
      rw [hsum]
      by_cases h : j = l <;> simp [h, hn]
    · intro k _
      exact ((hc k j).star.mul (hc k l)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · obtain ⟨g, hg⟩ := hs i k e
    have h := integral_mul_left_eq_self (μ := μ) (fun x => conj (T x i j) * T x k l) g
    simp only [hg, integral_neg] at h
    rw [ite_eq_right (fun h => e h.1)]
    exact neg_eq_self.mp h

end

variable [Fintype I]

def signAt (i j : I) : ℂ := if i = j then -1 else 1

def flipRow (i : I) : Gate I := by
  refine ⟨Matrix.diagonal (signAt i), ?_⟩
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have h : (fun j => signAt i j * star (signAt i) j) = fun _ => (1 : ℂ) := by
    funext j
    by_cases e : i = j <;> simp [signAt, e]
  rw [h, Matrix.diagonal_one]

def permRows (p : Equiv.Perm I) : Gate I := by
  refine ⟨p.permMatrix ℂ, ?_⟩
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

theorem flipRow_apply (i : I) (x : Gate I) (j k : I) :
    (flipRow i * x).val j k = signAt i j * x.val j k :=
  Matrix.diagonal_mul _ _ _ _

theorem permRows_apply (p : Equiv.Perm I) (x : Gate I) (j k : I) :
    (permRows p * x).val j k = x.val (p j) k := by
  change ((p.toPEquiv.toMatrix : Matrix I I ℂ) * x.val) j k = _
  rw [PEquiv.toMatrix_toPEquiv_mul]
  rfl

theorem gate_isotropic :
    Isotropic (haarGate I) Subtype.val (Fintype.card I : ℝ)⁻¹ := by
  have := gate_compact I
  refine isotropic_of_symmetry _ _ (fun i j => continuous_subtype_val.matrix_elem i j) (fun x => x.property.1) ?_ ?_
  · intro i k h
    exact ⟨flipRow i, fun x j l => by simp [flipRow_apply, signAt, h]⟩
  · intro i k
    exact ⟨permRows (Equiv.swap i k), fun x j => by simp [permRows_apply]⟩

section

variable {N : Type*} [LinearOrder N]

private theorem perm_pair (p q : Pair N) :
    ∃ σ : Equiv.Perm N, σ p.val.1 = q.val.1 ∧ σ p.val.2 = q.val.2 := by
  let τ := Equiv.swap p.val.1 q.val.1
  have h₁ : τ p.val.1 = q.val.1 := Equiv.swap_apply_left _ _
  have h₂ : τ p.val.2 ≠ q.val.1 := h₁ ▸ τ.injective.ne p.property.ne'
  let σ := Equiv.swap (τ p.val.2) q.val.2
  exact ⟨τ.trans σ, (show σ (τ p.val.1) = q.val.1 by
    rw [h₁, show σ q.val.1 = q.val.1 from Equiv.swap_apply_of_ne_of_ne h₂.symm q.property.ne]),
    Equiv.swap_apply_left _ _⟩

def pairSign (i : N) (p : Pair N) : ℂ := signAt i p.val.1 * signAt i p.val.2

private theorem pair_signs (p q : Pair N) (h : p ≠ q) :
    ∃ i, conj (pairSign i p) * pairSign i q = -1 := by
  rcases lt_trichotomy p.val.1 q.val.1 with h' | h' | h'
  · exact ⟨p.val.1, by simp [pairSign, signAt, h'.ne, p.property.ne,
      (h'.trans q.property).ne]⟩
  · have h'' : p.val.2 ≠ q.val.2 := fun e => h (Subtype.ext (Prod.ext h' e))
    have hq : p.val.2 ≠ q.val.1 := by rw [← h']; exact p.property.ne'
    exact ⟨p.val.2, by simp [pairSign, signAt, h'', hq, p.property.ne']⟩
  · exact ⟨q.val.1, by simp [pairSign, signAt, h'.ne, q.property.ne,
      (h'.trans p.property).ne]⟩

variable [Fintype N]

theorem wedge_flipRow (i : N) (x : Gate N) (p q : Pair N) :
    wedge (flipRow i * x).val p q = pairSign i p * wedge x.val p q := by
  simp only [wedge, Matrix.of_apply, flipRow_apply, pairSign]
  ring

theorem wedge_isotropic :
    Isotropic (haarGate N) (fun x => wedge x.val) (Fintype.card (Pair N) : ℝ)⁻¹ := by
  have := gate_compact N
  refine isotropic_of_symmetry _ _ ?_ ?_ ?_ ?_
  · intro i j
    simp only [wedge, Matrix.of_apply]
    have h (k l : N) : Continuous (fun x : Gate N => x.val k l) :=
      continuous_subtype_val.matrix_elem k l
    exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
  · intro x
    have hu : x.val.conjTranspose * x.val = 1 := x.property.1
    rw [← wedge_conjTranspose, ← wedge_mul, hu, wedge_one]
  · intro i k h
    obtain ⟨a, ha⟩ := pair_signs i k h
    refine ⟨flipRow a, fun x j l => ?_⟩
    rw [wedge_flipRow, wedge_flipRow, map_mul, mul_mul_mul_comm, ha, neg_one_mul]
  · intro i k
    obtain ⟨p, h₁, h₂⟩ := perm_pair i k
    exact ⟨permRows p, fun x j => by simp [wedge, permRows_apply, h₁, h₂]⟩

end

/-- Only the entry moments and the moments of two-by-two minors are
needed for a measured gate. -/
structure GateMoments {N : Type*} [LinearOrder N] [Fintype N] (μ : Measure (Gate N)) :
    Prop where
  first : Isotropic μ Subtype.val (Fintype.card N : ℝ)⁻¹
  second : Isotropic μ (fun x => wedge x.val) (Fintype.card (Pair N) : ℝ)⁻¹

theorem haarGate_moments {N : Type*} [LinearOrder N] [Fintype N] :
    GateMoments (haarGate N) := ⟨gate_isotropic, wedge_isotropic⟩

section

variable {N D : Type*} [LinearOrder N] [LinearOrder D]

def pairMap (e : D ↪o N) : Pair D ↪ Pair N where
  toFun p := ⟨(e p.val.1, e p.val.2), e.strictMono p.property⟩
  inj' := by
    intro p q h
    exact Subtype.ext (Prod.ext (e.injective (congrArg (fun x => x.val.1) h))
      (e.injective (congrArg (fun x => x.val.2) h)))

@[simp]
theorem wedge_transpose (M : Matrix D N ℂ) : wedge M.transpose = (wedge M).transpose := by
  ext
  simp [wedge, mul_comm]

variable [Fintype N]

/-- The physical submatrix, with no rescaling. The two embeddings
select the unpinned input and output words in basis order. -/
def filterGate (p q : D ↪o N) (x : Gate N) : Matrix D D ℂ := x.val.submatrix p q

theorem filterGate_continuous (p q : D ↪o N) : Continuous (filterGate p q) :=
  continuous_matrix fun i j => continuous_subtype_val.matrix_elem (p i) (q j)

theorem filterGate_first (p q : D ↪o N) {μ : Measure (Gate N)} (h : GateMoments μ) :
    Isotropic μ (filterGate p q) (Fintype.card N : ℝ)⁻¹ :=
  h.first.submatrix p.toEmbedding q.toEmbedding

theorem filterGate_second (p q : D ↪o N) {μ : Measure (Gate N)} (h : GateMoments μ) :
    Isotropic μ (fun x => wedge (filterGate p q x)) (Fintype.card (Pair N) : ℝ)⁻¹ :=
  h.second.submatrix (pairMap p) (pairMap q)

end

end Monitored
