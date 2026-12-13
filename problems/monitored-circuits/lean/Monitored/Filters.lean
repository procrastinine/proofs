module

public import Monitored.Series

/-!
# Independent measured gates in series

At each gate the free computational indices are in basis order.
A reversal transposes the transfer matrix. We allow different pins
and orientations for all factors.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Monitored

variable {D N : Type*} [LinearOrder D] [Fintype D] [LinearOrder N] [Fintype N]

structure Pins (D N : Type*) [LinearOrder D] [LinearOrder N] where
  out : D ↪o N
  inp : D ↪o N
  reverse : Bool

def Pins.matrix (p : Pins D N) (x : Gate N) : Matrix D D ℂ :=
  if p.reverse then (filterGate p.out p.inp x).transpose else filterGate p.out p.inp x

omit [Fintype D] in
theorem Pins.continuous (p : Pins D N) : Continuous p.matrix := by
  unfold matrix
  by_cases h : p.reverse = true
  · simp only [ite_eq_left h]
    exact (filterGate_continuous _ _).matrix_transpose
  · simp only [ite_eq_right h]
    exact filterGate_continuous _ _

theorem Pins.moments [Nontrivial D] (p : Pins D N) (hN : Fintype.card N = Fintype.card D ^ 2)
    {μ : Measure (Gate N)} (h : GateMoments μ) : FilterMoments μ p.matrix := by
  unfold matrix
  by_cases h' : p.reverse = true
  · simp only [ite_eq_left h']
    exact (measured_moments hN _ _ h).transpose
  · simp only [ite_eq_right h']
    exact measured_moments hN _ _ h

/-- B₀ Tₛ₋₁ B₁ ⋯ T₀ Bₛ for s independent samples. -/
def chain : (s : ℕ) → (Fin (s+1) → Matrix D D ℂ) → (Fin s → Pins D N) →
    (Fin s → Gate N) → Matrix D D ℂ
  | 0, B, _, _ => B 0
  | s+1, B, P, x =>
    chain s (B ∘ Fin.castSucc) (P ∘ Fin.succ) (x ∘ Fin.succ) * (P 0).matrix (x 0) *
      B (Fin.last (s+1))

theorem chain_continuous (s : ℕ) (B : Fin (s+1) → Matrix D D ℂ) (P : Fin s → Pins D N) :
    Continuous (chain s B P) := by
  induction s with
  | zero => exact continuous_const
  | succ s ih =>
    have h : Continuous (fun x : Fin (s+1) → Gate N => x ∘ Fin.succ) :=
      continuous_pi fun i => continuous_apply i.succ
    exact (((ih (B ∘ Fin.castSucc) (P ∘ Fin.succ)).comp h).matrix_mul
      ((P 0).continuous.comp (continuous_apply 0))).matrix_mul continuous_const

theorem split_average {Ω : Type*} [MeasurableSpace Ω] {s : ℕ}
    (μ : Fin (s+1) → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin s → Ω) × Ω → ℝ) :
    (∫ x, f (x ∘ Fin.succ, x 0) ∂Measure.pi μ) =
    ∫ y, f y ∂(Measure.pi fun i => μ i.succ).prod (μ 0) := by
  have h := measurePreserving_piFinSuccAbove (α := fun _ => Ω) μ 0
  have he := h.integral_comp' (fun z => f z.swap)
  simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
    Fin.succAbove_zero] at he
  exact he.trans (integral_prod_swap f)

variable [Nontrivial D]

theorem chain_bound (s : ℕ) (hN : Fintype.card N = Fintype.card D ^ 2)
    (B : Fin (s+1) → Matrix D D ℂ) (P : Fin s → Pins D N)
    (μ : Fin s → Measure (Gate N)) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ i, GateMoments (μ i)) : SeriesBound (Measure.pi μ) (chain s B P) s := by
  have := gate_compact N
  induction s with
  | zero => exact series_const _ (B 0)
  | succ s ih =>
    let C := chain s (B ∘ Fin.castSucc) (P ∘ Fin.succ)
    let F := (P 0).matrix
    let A := B (Fin.last (s+1))
    have hh : SeriesBound (Measure.pi fun i => μ i.succ) C s :=
      ih (B ∘ Fin.castSucc) (P ∘ Fin.succ) (fun i => μ i.succ) (fun i => hm i.succ)
    have hs := hh.extend (chain_continuous _ _ _) (P 0).continuous
      ((P 0).moments hN (hm 0)) A
    constructor
    have hav (g : Matrix D D ℂ → ℝ) :
        (∫ x, g (chain (s+1) B P x) ∂Measure.pi μ) =
        ∫ z, g (C z.1 * F z.2 * A) ∂(Measure.pi fun i => μ i.succ).prod (μ 0) :=
      split_average μ (fun z => g (C z.1 * F z.2 * A))
    rw [hav (fun M => mass (wedge M)), hav mass]
    exact hs.bound

/-- A common substitution for every finite family of linear output coordinates.
The laws may vary between gates. Only isotropy on the defining and exterior
square representations is required. Scalar normalizations cancel. -/
theorem design_filter_series (s : ℕ) (hN : Fintype.card N = Fintype.card D ^ 2)
    (B : Fin (s+1) → Matrix D D ℂ) (p : Fin s → Pins D N) (l r : Pins D N)
    (μ : Fin s → Measure (Gate N)) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ i, GateMoments (μ i)) (ν ν' : Measure (Gate N))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (hl : GateMoments ν)
    (hr : GateMoments ν') :
    let A := chain s B p
    let Q := observed (Measure.pi μ) ν ν' l.matrix r.matrix
    ∃ P : (Fin s → Gate N) → Matrix D D ℂ, Measurable P ∧
      (∀ x y z, (l.matrix y * P x * r.matrix z).rank ≤ 1) ∧
      ∀ (k : ℕ) (R : Fin k → Matrix D D ℂ),
        (∑ i, Q (R i) P) ≤ ∑ i, Q (R i) A ∧
        (∑ i, Q (R i) (fun x => A x - P x)) ≤
          √(loss D ^ s) * ∑ i, Q (R i) A := by
  have := gate_compact N
  have h := chain_bound s hN B p μ hm
  obtain ⟨P, hP, hrank, hQ⟩ := h.substitution (chain_continuous _ _ _) l.continuous
    (l.moments hN hl) r.continuous (r.moments hN hr)
  refine ⟨P, hP, hrank, fun k R => ⟨Finset.sum_le_sum (fun i _ => (hQ (R i)).1), ?_⟩⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have ha : 0 ≤ observed (Measure.pi μ) ν ν' l.matrix r.matrix (R i) (chain s B p) :=
    integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ =>
      Complex.normSq_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) ha)
  rw [mul_pow, Real.sq_sqrt (pow_nonneg loss_pos.le _)]
  exact (hQ (R i)).2

/-- Two end gates and s interior gates suffice. The same replacement
works for every linear readout R of the contracted matrix. All
gate measures in this statement are the normalized Haar probabilities. -/
theorem haar_filter_series (s : ℕ) (hN : Fintype.card N = Fintype.card D ^ 2)
    (B : Fin (s+1) → Matrix D D ℂ) (p : Fin s → Pins D N) (l r : Pins D N) :
    let μ := Measure.pi (fun _ : Fin s => haarGate N)
    let A := chain s B p
    let Q := observed μ (haarGate N) (haarGate N) l.matrix r.matrix
    ∃ P : (Fin s → Gate N) → Matrix D D ℂ, Measurable P ∧
      (∀ x y z, (l.matrix y * P x * r.matrix z).rank ≤ 1) ∧
      ∀ R, Q R P ≤ Q R A ∧
        (Q R (fun x => A x - P x))^2 ≤ loss D ^ s * (Q R A)^2 := by
  have := gate_compact N
  have h := chain_bound s hN B p (fun _ => haarGate N) (fun _ => haarGate_moments)
  exact h.substitution (chain_continuous _ _ _) l.continuous
    (l.moments hN haarGate_moments) r.continuous (r.moments hN haarGate_moments)

end Monitored
