module

public import Mbl.Localization.SpinMemory
public import Mbl.Localization.SpinSupport
public import Mbl.Localization.Tail
public import Mbl.Localization.Truncation

/-!
# Exponentially localized integrals of motion on the spin chain

At every radius a conserved sign can be approximated by a traceless
Hermitian sign on the corresponding physical interval. The estimate
is in operator norm and therefore also controls commutators with any
observable supported outside the interval.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix MeasureTheory Mbl.Memory Mbl.Memory.Ising Mbl.Memory.ProductSystem Mbl.Probability
open scoped ENNReal Matrix.Norms.L2Operator

namespace Spin

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {i : I}
    {A H : Matrix I I ℝ} {M t ρ β s d : ℝ} {Q : Operator I}

/-- Error of a strictly local sign at distance twice the argument. -/
def tailError (d : ℝ) (R : ℕ) : ℝ := 128 * d ^ (R + 1) / (1 - d)

/-- Locality in the physical tensor product, with sign approximants at
every scale. The approximants can depend on the sample and the radius. -/
def QuasiLocalSign (p : I → ℤ) (i : I) (Q : Operator I) (d : ℝ) : Prop :=
  ∀ R : ℕ, ∃ Y : Operator I,
    OnSites (window (distance p i) (2 * R)) (Y : Op (fun _ : I => Bool)) ∧
    Y.IsHermitian ∧ Y * Y = 1 ∧ trace Y = 0 ∧ ‖Q - Y‖ ≤ tailError d R

theorem quasiLocal_of_localized (hp : Function.Injective p) {U : Modes H}
    (h : LocalizedAt p i U d) (hd : 0 ≤ d) (hd' : d < 1 / 17) :
    QuasiLocalSign p i (dressedSpin hp U i) d := by
  intro R
  have hl := leakage_small h hp hd hd'
  have hc := ((U.assigned i hl).center hl)
  have hin : i ∈ window (distance p i) (2 * R) := by simp
  obtain ⟨v, hv, hs, he⟩ := (fermions hp).truncate_spin (U.row_sum (U.assignment i))
    hin (lt_trans (by norm_num) hc)
  let F := (fermions hp).single v hv
  refine ⟨charge ((fermions hp).wave v), wave_onSites hp hs, charge_selfAdjoint _,
    F.charge_sq (), F.charge_trace (), he.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (h.absolute_tail hp hd (by linarith) hl R)
    (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by unfold tailError; ring)

/-- Every exterior observable has an exponentially small commutator with
the conserved sign. There is no prefactor for the size of its support. -/
theorem QuasiLocalSign.exterior (h : QuasiLocalSign p i Q d) (R : ℕ)
    {S : Finset I} {X : Operator I}
    (hx : OnSites S (X : Op (fun _ : I => Bool)))
    (hs : Disjoint (window (distance p i) (2 * R)) S) :
    ‖Q * X - X * Q‖ ≤ 2 * tailError d R * ‖X‖ := by
  obtain ⟨Y, hy, _, _, _, he⟩ := h R
  have hc : Q * X - X * Q = (Q - Y) * X - X * (Q - Y) := by
    rw [sub_mul, mul_sub, (hy.commute hx hs).eq]
    abel
  rw [hc]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [mul_comm ‖X‖, ← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (norm_nonneg _)

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]

/-- At fixed hopping strength, one and the same sign is conserved, close
to the physical spin and exponentially localized on physical intervals.
The same event gives all-time memory and the infinite-time average. -/
theorem exchange_localization (hμ : ∀ k, ConditionalBound μ k (powerLaw ρ β))
    (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hsβ : s < β)
    (hp : Function.Injective p) (ha : PathMatrix p A) (hA : A.IsHermitian)
    (ht : 0 < t) (ht' : t ≤ 1) (h : Hopping A (t ^ 2))
    (hb : failureRate ρ β s t < 1) (hd : decayRate M t < 1 / 17)
    (hm : ∀ᵐ x ∂μ, DiagonalBound A x M) (i : I) :
    let b := failureRate ρ β s t
    let d := decayRate M t
    μ {x | ¬ (SpinMemory (exchange (A + diagonal x)) (siteZ i)
      (observable hp hA x i) (spinError d) ∧
      QuasiLocalSign p i (observable hp hA x i) d)} ≤ ENNReal.ofReal (4 * b / (1 - b)) := by
  refine (measure_mono ?_).trans (anderson hμ hρ hs hsβ hp ha ht ht' h hb hm i)
  intro x hx
  exact ⟨modeBasis hA x, fun hl => hx
    ⟨memory_of_localized hp (path_diagonal ha x) hl (decayRate_nonneg _ ht.le) hd,
      quasiLocal_of_localized hp hl (decayRate_nonneg _ ht.le) hd⟩⟩

end Spin

end Mbl.Localization
