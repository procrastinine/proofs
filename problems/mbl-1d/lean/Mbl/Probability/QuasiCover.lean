module

public import Mbl.Probability.Singular
public import Mbl.Probability.Tensor

/-!
# Spectral packet separation under one-coordinate resampling

A pair of approximate eigenstates at a common energy gives an approximate
null vector of a tensor difference. This yields a uniform test over all
states and all energies at once, including superpositions of levels.
-/

@[expose] public section
noncomputable section

open Finset Matrix MeasureTheory Function
open scoped ENNReal

namespace Mbl.Probability

open Packet

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

@[fun_prop]
lemma Packet.continuous_size : Continuous (size : (ι → ℂ) → ℝ) := by
  have he : (size : (ι → ℂ) → ℝ) = fun x => Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
    funext x
    rw [← size_sq, Real.sqrt_sq (size_nonneg _)]
  rw [he]
  fun_prop

lemma measurableSet_quasiVisible {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [OpensMeasurableSpace X] [SigmaCompactSpace X]
    {H T : X → Matrix ι ι ℂ} (hH : Continuous H) (hT : Continuous T) (w z : ℝ) :
    MeasurableSet {s | QuasiVisible (H s) (T s) w z} := by
  let W := X × ℝ × (ι → ℂ) × (ι → ℂ)
  let e : W → ℝ := fun s => s.2.1
  let x : W → ι → ℂ := fun s => s.2.2.1
  let y : W → ι → ℂ := fun s => s.2.2.2
  have he : Continuous e := continuous_snd.fst
  have hx : Continuous x := continuous_snd.snd.fst
  have hy : Continuous y := continuous_snd.snd.snd
  let L : W → Matrix ι ι ℂ := fun s => H s.1
  let B : W → Matrix ι ι ℂ := fun s => T s.1
  have hL : Continuous L := hH.comp continuous_fst
  have hB : Continuous B := hT.comp continuous_fst
  let C : Set W := {s | size (x s) = 1 ∧ size (y s) = 1 ∧
    size (L s *ᵥ x s - (e s : ℂ) • x s) ≤ w ∧
    size (L s *ᵥ y s - (e s : ℂ) • y s) ≤ w ∧
    z ≤ ‖elem (x s) (B s) (x s) - elem (y s) (B s) (y s)‖}
  have hC : IsClosed C := by
    dsimp only [C, elem]
    refine IsClosed.and (isClosed_eq ?_ continuous_const)
      (IsClosed.and (isClosed_eq ?_ continuous_const)
      (IsClosed.and (isClosed_le ?_ continuous_const)
      (IsClosed.and (isClosed_le ?_ continuous_const) (isClosed_le continuous_const ?_))))
    all_goals fun_prop
  have eq : {s | QuasiVisible (H s) (T s) w z} = Prod.fst '' C := by
    ext s
    constructor
    · rintro ⟨a, p, q, h⟩
      exact ⟨(s,a,p,q), h, rfl⟩
    · rintro ⟨⟨s,a,p,q⟩, h, rfl⟩
      exact ⟨a,p,q,h⟩
  obtain ⟨U,hU,hU'⟩ := IsSigmaCompact.image continuous_fst
    (isSigmaCompact_univ.of_isClosed_subset hC (Set.subset_univ C))
  rw [eq, ← hU']
  exact MeasurableSet.iUnion fun m => (hU m).measurableSet

/-- The two Hamiltonians, the two observables and the dimensions may
differ. Only the sum of the two residuals is charged. -/
def QuasiCross (H T : Matrix ι ι ℂ) (G B : Matrix κ κ ℂ) (w z : ℝ) : Prop :=
  ∃ (e : ℝ) (x : ι → ℂ) (y : κ → ℂ), size x = 1 ∧ size y = 1 ∧
    size (H *ᵥ x - (e : ℂ) • x) + size (G *ᵥ y - (e : ℂ) • y) ≤ w ∧
    z ≤ ‖elem x T x - elem y B y‖

variable [DecidableEq ι] [DecidableEq κ] {w z : ℝ}

theorem QuasiCross.singular {H T : Matrix ι ι ℂ} {G B : Matrix κ κ ℂ}
    (h : QuasiCross H T G B w z) (hH : H.IsHermitian) (hG : G.IsHermitian) :
    SingularVisible (Tensor.diff H G) (Tensor.diff T B) w z := by
  obtain ⟨e,x,y,hx,hy,hr,hv⟩ := h
  have hs := (Tensor.diff_residual H G hx hy e).trans hr
  have hu : size (Tensor.vec x y) = 1 := by rw [Tensor.size_vec, hx, hy, one_mul]
  refine ⟨_, _, hu, hu, ?_, hs, ?_⟩
  · rw [(Tensor.diff_hermitian hH hG).eq]
    exact hs
  · change z ≤ ‖elem _ _ _‖
    rwa [Tensor.diff_diag _ _ hx hy]

theorem affine_quasi_cross_cover (H T : Matrix ι ι ℂ) (G B : Matrix κ κ ℂ)
    (h : ∀ s : ℝ, (H + (s : ℂ) • T).IsHermitian)
    (g : ∀ s : ℝ, (G + (s : ℂ) • B).IsHermitian)
    (hw : 0 < w) (hz : 0 < z) :
    ∃ t : Finset ℝ, t.card ≤ 2 * (Tensor.diff T B).rank ∧
      {s : ℝ | QuasiCross (H + (s : ℂ) • T) T (G + (s : ℂ) • B) B w z} ⊆
        ⋃ c ∈ t, Set.Icc (c - 4 * w / z) (c + 4 * w / z) := by
  obtain ⟨t,ht,hc⟩ := affine_singular_cover (Tensor.diff H G) (Tensor.diff T B) hw hz
  refine ⟨t, ht, fun s hs => hc ?_⟩
  have hv := QuasiCross.singular hs (h s) (g s)
  rwa [Tensor.diff_line] at hv

theorem affine_quasi_cover (H T : Matrix ι ι ℂ)
    (h : ∀ s : ℝ, (H + (s : ℂ) • T).IsHermitian) (hw : 0 < w) (hz : 0 < z) :
    ∃ t : Finset ℝ, t.card ≤ 2 * (Tensor.diff T T).rank ∧
      {s : ℝ | QuasiVisible (H + (s : ℂ) • T) T w z} ⊆
        ⋃ c ∈ t, Set.Icc (c - 8 * w / z) (c + 8 * w / z) := by
  obtain ⟨t,ht,hc⟩ := affine_quasi_cross_cover H T H T h h (by positivity : 0 < 2 * w) hz
  rw [show 4 * (2 * w) / z = 8 * w / z by ring] at hc
  refine ⟨t, ht, ?_⟩
  rintro s ⟨e,x,y,hx,hy,hr,hs,hv⟩
  exact hc ⟨e,x,y,hx,hy,by rw [two_mul]; exact add_le_add hr hs,hv⟩

variable {q : ℝ → ℝ≥0∞}

theorem affine_quasi_measure_rank (H T : Matrix ι ι ℂ)
    (h : ∀ s : ℝ, (H + (s : ℂ) • T).IsHermitian)
    {μ : Measure ℝ} (hμ : IntervalBound μ q) (hw : 0 < w) (hz : 0 < z) :
    μ {s : ℝ | QuasiVisible (H + (s : ℂ) • T) T w z} ≤
      2 * (Tensor.diff T T).rank * q (16 * w / z) := by
  obtain ⟨_,ht,hc⟩ := affine_quasi_cover H T h hw hz
  have hh := hμ.of_cover (by positivity) ht hc
  rw [show 2 * (8 * w / z) = 16 * w / z by ring] at hh
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh

theorem affine_quasi_measure (H T : Matrix ι ι ℂ)
    (h : ∀ s : ℝ, (H + (s : ℂ) • T).IsHermitian)
    {μ : Measure ℝ} (hμ : IntervalBound μ q) (hw : 0 < w) (hz : 0 < z) :
    μ {s : ℝ | QuasiVisible (H + (s : ℂ) • T) T w z} ≤
      2 * (Fintype.card ι : ℝ≥0∞) ^ 2 * q (16 * w / z) := by
  refine (affine_quasi_measure_rank H T h hμ hw hz).trans ?_
  have hle : (Tensor.diff T T).rank ≤ Fintype.card ι ^ 2 := by
    simpa [sq] using (Tensor.diff T T).rank_le_card_width
  gcongr
  exact_mod_cast hle

/-- One-coordinate estimate for an arbitrary correlated law satisfying
the interval bound conditionally at i. -/
theorem ConditionalBound.quasi_measure {I : Type*} [Fintype I] [DecidableEq I]
    {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {i : I}
    (hi : ConditionalBound μ i q) {H : (I → ℝ) → Matrix ι ι ℂ} {T : Matrix ι ι ℂ}
    (hH : Continuous H) (h : ∀ x, (H x).IsHermitian)
    (hl : ∀ x t, H (update x i t) = H x + ((t - x i : ℝ) : ℂ) • T)
    (hw : 0 < w) (hz : 0 < z) :
    μ {x | QuasiVisible (H x) T w z} ≤
      2 * (Fintype.card ι : ℝ≥0∞) ^ 2 * q (16 * w / z) := by
  refine hi.section_bound (measurableSet_quasiVisible hH continuous_const _ _) ?_
  intro x ν hν
  let A := H (update x i 0)
  have he (t : ℝ) : H (update x i t) = A + (t : ℂ) • T := by
    simpa [A] using hl (update x i 0) t
  have ha (t : ℝ) : (A + (t : ℂ) • T).IsHermitian := by rw [← he]; exact h _
  refine (measure_mono ?_).trans (affine_quasi_measure A T ha hν hw hz)
  intro t ht
  change QuasiVisible (H (update x i t)) T w z at ht
  rwa [he] at ht

end Mbl.Probability
