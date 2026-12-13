module

public import Mbl.Sun.Fiber

/-!
# Memory with arbitrary diagonal interactions

A boundary condition specifies a spin-up and spin-down Hamiltonian
at the preceding length. Its index set can be arbitrarily large and
can change at every step. The same disorder is used in all branches.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence

open Matrix Complex MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator

/-- One index t can represent a whole configuration of the sites to
the right. Fixing the next spin to s gives an old index tr n t s. -/
structure Branches (ι : Type) [Fintype ι] [DecidableEq ι] (τ : ℕ → Type) where
  D : τ 0 → Bool → Matrix ι ι ℂ
  V : τ 0 → Matrix (ι × Bool) (ι × Bool) ℂ
  tr : ∀ n, τ (n+1) → Bool → τ n
  W : ∀ n : ℕ, τ (n+1) → Sample n → Matrix (States ι n × Bool) (States ι n × Bool) ℂ
  herm : ∀ t s, (D t s).IsHermitian
  start : ∀ t, Reverses (V t)
  reversing : ∀ n t x, Reverses (W n t x)
  measurable : ∀ n t, StronglyMeasurable (W n t)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {τ : ℕ → Type}

def initialSpin (ι : Type) [DecidableEq ι] (n : ℕ) : Matrix (States ι n) (States ι n) ℂ :=
  Nat.rec (motive := fun k => Matrix (States ι k) (States ι k) ℂ) (spin ι)
    (fun _ Z => extend Z) n

omit [Fintype ι] [Nonempty ι] in
theorem initial_herm (n : ℕ) : (initialSpin ι n).IsHermitian := by
  induction n with
  | zero => exact spin_hermitian
  | succ n ih => exact extend_hermitian ih

omit [Nonempty ι] in
theorem initial_square (n : ℕ) : initialSpin ι n * initialSpin ι n = 1 := by
  induction n with
  | zero => exact spin_square
  | succ n ih =>
    change extend (initialSpin ι n) * extend (initialSpin ι n) = 1
    rw [← extend_mul, ih, extend_one]

omit [DecidableEq ι] [Nonempty ι] in
theorem states_card (n : ℕ) :
    (Fintype.card (States ι n) : ℝ) = (Fintype.card ι : ℝ) * 2^(n+1) := by
  induction n with
  | zero =>
    change (Fintype.card (ι × Bool) : ℝ) = _
    simp
  | succ n ih =>
    change (Fintype.card (States ι n × Bool) : ℝ) = _
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, ih,
      pow_succ _ (_+1), mul_assoc]

namespace Branches

variable (C : Branches ι τ) {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {ρ w v k B : ℕ → ℝ} {N : ℝ}

def run (n : ℕ) : τ n → Fiber (Sample n) (States ι n) :=
  Nat.rec (motive := fun j => τ j → Fiber (Sample j) (States ι j))
    (fun t => Fiber.first (C.herm t) (C.start t))
    (fun j F t => Fiber.append (Ω := Sample j) (ι := States ι j) (fun s => F (C.tr j t s))
      (C.measurable j t) (C.reversing j t)) n

def amplitude (n : ℕ) (t : τ n) (ω : ℕ → ℝ) (u : ℝ) :=
  corr ((C.run n t).H (take n ω)) (initialSpin ι n) u

def loss (n : ℕ) (t : τ n) (ω : ℕ → ℝ) :=
  worst ((C.run n t).H (take n ω)) (initialSpin ι n)

omit [Nonempty ι] in
theorem loss_eq (n : ℕ) (t : τ n) (ω : ℕ → ℝ) :
    C.loss n t ω = ⨆ u, 1 - C.amplitude n t ω u := rfl

theorem loss_integral (ν : ℕ → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (n : ℕ) (t : τ n) :
    (∫ ω, C.loss n t ω ∂Measure.infinitePi ν) =
    ∫ x, worst ((C.run n t).H x) (initialSpin ι n) ∂law ν n := by
  rw [← take_law ν n, integral_map (take_measurable n).aemeasurable
    (worst_measurable (C.run n t).measurable (C.run n t).herm
      (initial_herm _) (initial_square _)).aestronglyMeasurable]
  rfl

structure Costs (C : Branches ι τ) (ν : ℕ → Measure ℝ) (ρ w k : ℕ → ℝ) : Prop where
  density : ∀ j, BoundedDensity (ν j) (ρ j)
  positive : ∀ j, 0 < w j
  finer : ∀ j, w (j+1) ≤ w j
  start : ∀ t, price (ρ 0) (w 0) (C.V t) ≤ k 0
  finite : ∀ n t, Integrable (fun x => price (ρ (n+1)) (w (n+1)) (C.W n t x)) (law ν n)
  mean : ∀ n t, (∫ x, price (ρ (n+1)) (w (n+1)) (C.W n t x) ∂law ν n) ≤ k (n+1)

structure Moments (C : Branches ι τ) (ν : ℕ → Measure ℝ) (B : ℕ → ℝ) : Prop where
  start : ∀ t, hsSq (C.V t) ≤ B 0
  finite : ∀ n t, Integrable (fun x => hsSq (C.W n t x)) (law ν n)
  mean : ∀ n t, (∫ x, hsSq (C.W n t x) ∂law ν n) ≤ B (n+1)

omit [Nonempty ι] in
theorem costs (hN : (Fintype.card ι : ℝ) ≤ N) (hν : ∀ j, BoundedDensity (ν j) (ρ j))
    (hb : C.Moments ν B) (hw : ∀ j, 0 < w j) (hl : ∀ j, w (j+1) ≤ w j) :
    C.Costs ν ρ w (fun j => Path.rate N (ρ j) B w j) := by
  have hd (j : ℕ) : (Fintype.card (States ι j) : ℝ) ≤ N * 2^(j+1) := by
    rw [states_card]
    exact mul_le_mul_of_nonneg_right hN (by positivity)
  refine ⟨hν,hw,hl,?_,?_,?_⟩
  · intro t
    have hρ := (hν 0).1
    have hp := hw 0
    exact add_le_add (mul_le_mul_of_nonneg_left (hb.start t) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd 0) (by norm_num)) (by positivity))
  · intro n t
    exact ((hb.finite n t).const_mul _).add (integrable_const _)
  · intro n t
    have hρ := (hν (n+1)).1
    have hp := hw (n+1)
    unfold price Path.rate
    rw [integral_add ((hb.finite n t).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb.mean n t) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd (n+1)) (by norm_num)) (by positivity))

end Branches

end Mbl.Sun.Sequence
