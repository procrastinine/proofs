module

public import Mbl.Memory.IsingMemory
public import Mbl.Memory.ClassicalGaps
public import Mathlib.Data.Int.Interval

/-!
# Memory for a chain with every spin active

The sites can occupy any finite subset of the integer line. The diagonal
interaction can be inhomogeneous and can involve any subset of a bounded
interval. The disorder estimate concerns a fixed center and is uniform in
the size of the chain. A single good event works simultaneously for all
small transverse fields and all times in the stated interval.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

open MeasureTheory Mbl.Probability
open scoped ENNReal

variable {I : Type*} [DecidableEq I] [Fintype I]
variable {W D : Bits I → ℝ} {V : I → ℝ} {j : I} {B : ℕ → Finset I}
    {k : ℕ} {M δ a τ ε : ℝ}
variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}

/-- The physical spin stays close in operator norm and retains its trace
autocorrelation over a whole interval of positive and negative times. -/
def MemoryWindow (D : Bits I → ℝ) (V : I → ℝ) (j : I) (τ ε : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ τ →
    ‖orbit (hamiltonian D V) (siteZ j) t - siteZ j‖ ≤ ε ∧
    1 - corr (hamiltonian D V) (siteZ j) t ≤ ε ^ 2 / 2

theorem Control.window (h : Control D V j B k M δ a) (ha : a < 1)
    (he : 2 * (a / (1 - a)) + τ * (2 * M * a ^ k) ≤ ε) :
    MemoryWindow D V j τ ε := by
  intro t ht
  have hb : ‖orbit (hamiltonian D V) (siteZ j) t - siteZ j‖ ≤ ε :=
    (h.motion ha t).trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ht (mul_nonneg
        (mul_nonneg (by norm_num) h.mass_nonneg) (pow_nonneg h.nonnegative k)))).trans he)
  refine ⟨hb, ?_⟩
  rw [corr_deficit_eq (hamiltonian_hermitian D V) (siteZ_hermitian j) (siteZ_sq j)]
  exact div_le_div_of_nonneg_right
    ((hsSq_le_sq_opNorm _).trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)) (by norm_num)

/-- The same event controls all transverse fields satisfying the final
local mass bound. Exactly `k+1` divisions require only a gap on `B k`. -/
theorem control_failure_measure (hj : j ∈ B 0) (hb : Monotone B)
    (hw : ∀ r ≤ k, Influence W (B r) (B (r + 1)))
    (hμ : ∀ i ∈ B k, ConditionalBound μ i q)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hsmall : 2 * M ≤ a * δ) :
    μ {h | ∃ V, (∑ i ∈ B (k + 1), |V i|) ≤ M ∧
      ¬ Control (energy W h) V j B (k + 1) M δ a} ≤
        (2 : ℝ≥0∞) ^ ((B (k + 1)).card + (B k).card) * q δ := by
  refine (measure_mono ?_).trans
    (gap_failure_measure (hw k le_rfl) (hb (Nat.le_succ _)) hμ hδ.le)
  rintro h ⟨V, hm, hc⟩ hg
  apply hc
  refine ⟨hj, hb, ?_, fun r hr => Gap.restrict hg (hb (Nat.le_of_lt_succ hr)),
    hm, hδ, ha, hsmall⟩
  intro r hr
  exact ((hw r (Nat.le_of_lt_succ hr)).energy (hb (Nat.le_succ _)) h).spread fun _ hi _ => hi

namespace Chain

variable {p : I → ℤ} {R : ℕ}

/-- Interval centered at `j`, with one shell per step and shell width `R`. -/
def ball (p : I → ℤ) (j : I) (R r : ℕ) : Finset I :=
  Finset.univ.filter fun i => |p i - p j| ≤ (r * R : ℕ)

omit [DecidableEq I] in
theorem mem_ball {i : I} {r : ℕ} :
    i ∈ ball p j R r ↔ |p i - p j| ≤ (r * R : ℕ) := by simp [ball]

omit [DecidableEq I] in
theorem center (p : I → ℤ) (j : I) (R : ℕ) : j ∈ ball p j R 0 := by simp [ball]

omit [DecidableEq I] in
theorem nested (p : I → ℤ) (j : I) (R : ℕ) : Monotone (ball p j R) := by
  intro r s hrs i hi
  exact mem_ball.mpr ((mem_ball.mp hi).trans (by exact_mod_cast Nat.mul_le_mul_right R hrs))

omit [DecidableEq I] in
theorem next_shell {i l : I} {r : ℕ} (hi : i ∈ ball p j R r) (hil : |p l - p i| ≤ R) :
    l ∈ ball p j R (r + 1) := by
  rw [mem_ball, Nat.succ_mul]
  have h := (abs_sub_le (p l) (p i) (p j)).trans (add_le_add hil (mem_ball.mp hi))
  omega

omit [DecidableEq I] in
theorem ball_card (hp : Function.Injective p) (j : I) (R r : ℕ) :
    (ball p j R r).card ≤ 2 * (r * R) + 1 := by
  let s := Finset.Icc (p j - (r * R : ℕ)) (p j + (r * R : ℕ))
  have hin : Set.MapsTo p ↑(ball p j R r) ↑s := by
    intro i hi
    have h := abs_le.mp (mem_ball.mp hi)
    exact Finset.mem_Icc.mpr (by omega)
  refine (Finset.card_le_card_of_injOn p hin hp.injOn).trans ?_
  dsimp [s]
  rw [Int.card_Icc]
  omega

/-- Every one-shell enlargement suffices to evaluate classical energy
differences. This condition concerns only the deterministic interaction. -/
def FiniteRange (p : I → ℤ) (R : ℕ) (W : Bits I → ℝ) : Prop :=
  ∀ j r, Influence W (ball p j R r) (ball p j R (r + 1))

omit [DecidableEq I] in
/-- An arbitrary sum of local energies has finite range when every term
depends only on a set of diameter at most `R`. -/
theorem finiteRange_sum {L : Type*} [Fintype L] (A : L → Finset I) (Φ : L → Bits I → ℝ)
    (hd : ∀ l, ∀ i ∈ A l, ∀ k ∈ A l, |p i - p k| ≤ R)
    (hs : ∀ l x y, (∀ i ∈ A l, x i = y i) → Φ l x = Φ l y) :
    FiniteRange p R (fun x => ∑ l, Φ l x) := by
  intro j r x y hxy u v huv hxu hyv
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases he : ∃ i ∈ A l, i ∈ ball p j R r
  · obtain ⟨i, hi, h⟩ := he
    have ha (k : I) (hk : k ∈ A l) := next_shell h (hd l k hk i hi)
    rw [hs l x u (fun k hk => hxu k (ha k hk)), hs l y v (fun k hk => hyv k (ha k hk))]
  · have ha (i : I) (hi : i ∈ A l) : i ∉ ball p j R r := fun h => he ⟨i, hi, h⟩
    rw [hs l x y (fun i hi => hxy i (ha i hi)), hs l u v (fun i hi => huv i (ha i hi)),
      sub_self, sub_self]

/-- Ordered pair interactions. Setting the reverse orientation to zero
counts each bond once. -/
def bonds (J : I → I → ℝ) (x : Bits I) : ℝ :=
  ∑ e : I × I, J e.1 e.2 * spin e.1 x * spin e.2 x

theorem finiteRange_bonds {J : I → I → ℝ}
    (hJ : ∀ i k, J i k ≠ 0 → |p i - p k| ≤ R) : FiniteRange p R (bonds J) := by
  let A : I × I → Finset I := fun e => if J e.1 e.2 = 0 then ∅ else {e.1, e.2}
  refine finiteRange_sum A (fun e x => J e.1 e.2 * spin e.1 x * spin e.2 x) ?_ ?_
  · rintro ⟨i, k⟩ l hl m hm
    by_cases h : J i k = 0
    · simp [A, h] at hl
    · simp [A, h] at hl hm
      rcases hl with rfl | rfl <;> rcases hm with rfl | rfl <;>
        first | simp | exact hJ _ _ h | rw [abs_sub_comm]; exact hJ _ _ h
  · rintro ⟨i, k⟩ x y hxy
    by_cases h : J i k = 0
    · simp [h]
    · have hi : x i = y i := hxy i (by simp [A, h])
      have hk : x k = y k := hxy k (by simp [A, h])
      simp [spin, hi, hk]

omit [DecidableEq I] in
theorem ball_mass {γ : ℝ} (hp : Function.Injective p) (j : I) (R r : ℕ)
    (hv : ∀ i ∈ ball p j R r, |V i| ≤ γ) (hg : 0 ≤ γ) :
    ∑ i ∈ ball p j R r, |V i| ≤ (2 * ((r * R : ℕ) : ℝ) + 1) * γ := by
  refine (Finset.sum_le_card_nsmul _ _ γ hv).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ball_card hp j R r) hg

/-- An exceptional event for memory on a finite chain. Only the transverse
fields within the last interval need an upper bound. Neither the estimate
nor the required smallness depends on the total number of sites. -/
theorem memory_failure_measure {γ : ℝ} (hp : Function.Injective p) (hR : 1 ≤ R) (hw : FiniteRange p R W)
    (hμ : ∀ i ∈ ball p j R k, ConditionalBound μ i q) (hg : 0 ≤ γ)
    (hδ : 0 < δ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hm : (2 * (((k + 1) * R : ℕ) : ℝ) + 1) * γ ≤ M)
    (hsmall : 2 * M ≤ a * δ)
    (he : 2 * (a / (1 - a)) + τ * (2 * M * a ^ (k + 1)) ≤ ε) :
    μ {h | ∃ V, (∀ i ∈ ball p j R (k + 1), |V i| ≤ γ) ∧
      ¬ MemoryWindow (energy W h) V j τ ε} ≤
        (2 : ℝ≥0∞) ^ (4 * (k + 1) * R) * q δ := by
  refine (measure_mono ?_).trans
    ((control_failure_measure (center p j R) (nested p j R) (fun r _ => hw j r)
      hμ hδ ha hsmall).trans ?_)
  · rintro h ⟨V, hv, hf⟩
    exact ⟨V, (ball_mass hp j R _ hv hg).trans hm, fun hc => hf (hc.window ha1 he)⟩
  · refine mul_le_mul_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) ?_) _
    have h1 := ball_card hp j R (k + 1)
    have h2 := ball_card hp j R k
    nlinarith

end Chain

end Ising
end Mbl.Memory
