module

public import Mbl.TraceBasis.Criterion
public import Mbl.TraceBasis.FlowMean

/-!
# Exact prediction and finite diagonal tests

A label on the coordinates of a finite block can be observed in all
larger blocks. The error of this test counts both transfer between
distinct labels and loss out of the finite block. It is enough that
each fixed initial coordinate test can be passed with arbitrary
precision near a point of the trace completion. Then the optimal
prediction error at that point is zero, and every finite coordinate
test obeys a uniform quadratic bound.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Filter UniformSpace
open scoped Topology

namespace Tower

variable (T : Tower) {m n : ℕ} {x : T.Limit}

/-- Read the coordinates of a fixed initial block at a larger level. -/
def read (h : m ≤ n) : (T.layer n).K → (T.layer m).K :=
  Nat.leRecOn (motive := fun i => (T.layer i).K → (T.layer m).K)
    h (fun {i} => oldLabel (T.step i).split) id

lemma read_self : T.read (le_rfl : m ≤ m) = id := by rw [read, Nat.leRecOn_self]

lemma read_add (h : m ≤ n) :
    T.read (Nat.le_succ_of_le h) = oldLabel (T.step n).split (T.read h) :=
  Nat.leRecOn_succ (motive := fun i => (T.layer i).K → (T.layer m).K)
    (next := fun {i} => oldLabel (T.step i).split) h id

theorem transition_mono (h : m ≤ n) (U : Field (T.layer m)) :
    U.transition id ≤ (T.carry h U).transition (T.read h) := by
  induction n, h using Nat.le_induction with
  | base => rw [carry_self, read_self]
  | succ n h ih =>
    rw [carry_add _ h, read_add _ h]
    exact ih.trans ((T.step n).transition_mono _ _)

/-- Each fixed set of initial coordinates can be predicted with
arbitrarily small transfer and loss out of the approximating layer.
The approximating basis may be chosen separately for every test. -/
def Passes (x : T.Limit) : Prop :=
  ∀ m, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ h : m ≤ n, ∃ U : Field (T.layer n),
    dist x (T.point U) < ε ∧ U.transition (T.read h) + T.e n < ε

/-- One bound for every labeling of every finite layer. -/
theorem test_bound (hx : T.Exact x) (U : Field (T.layer m))
    {H : Type*} [DecidableEq H] (q : (T.layer m).K → H) :
    U.transition q + T.e m ≤ 2 * dist x (T.point U) ^ 2 := by
  have hd := T.rms_lipschitz.dist_le_mul x (T.point U)
  rw [show T.rms x = 0 from hx, rms_point, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _), NNReal.coe_one, one_mul] at hd
  exact (U.transition_error q).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp hd).2
    (by norm_num))

theorem passes (hx : T.Exact x) : T.Passes x := by
  intro m ε hε
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x
    (min ε (Real.sqrt (ε / 2))) (by positivity)
  let n := max m a.level
  let U := T.carry (le_max_right m a.level) a.basis
  have hd : dist x (T.point U) < min ε (Real.sqrt (ε / 2)) := by
    unfold U
    rw [point_carry]
    exact ha
  refine ⟨n, le_max_left _ _, U, (lt_min_iff.mp hd).1, (T.test_bound hx U _).trans_lt ?_⟩
  have hs := (Real.lt_sqrt dist_nonneg).mp (lt_min_iff.mp hd).2
  linarith only [hs]

theorem exact_of_passes (hx : T.Passes x) : T.Exact x := by
  have hb (ε : ℝ) (hε : 0 < ε) : |T.rms x| ≤ 7 * ε := by
    have hp : 0 < min ε (ε ^ 2) := by positivity
    obtain ⟨m, h₀, U, hu, hq⟩ := hx 0 _ hp
    obtain ⟨n, h, V, hv, ht⟩ := hx m _ hp
    have hl : T.e m ≤ ε ^ 2 := by
      linarith only [U.transition_nonneg (T.read h₀), (lt_min_iff.mp hq).2]
    have hr : V.transition (T.read h) ≤ ε ^ 2 := by
      linarith only [T.nonneg n, (lt_min_iff.mp ht).2]
    have hd : (T.carry h U).square V ≤ (2 * ε)^2 := by
      rw [← point_square, point_carry]
      refine pow_le_pow_left₀ dist_nonneg ?_ _
      have he := dist_triangle (T.point U) x (T.point V)
      rw [dist_comm (T.point U) x] at he
      linarith only [he, (lt_min_iff.mp hu).1, (lt_min_iff.mp hv).1]
    have he : U.error ≤ (6 * ε)^2 := by
      have hU : U.error ≤ U.transition id + T.e m := U.error_transition
      linarith only [hU, hl, hr, hd, T.transition_mono h U,
        (T.carry h U).transition_change V (T.read h), sq_nonneg ε]
    have hs : Real.sqrt U.error ≤ 6 * ε := Real.sqrt_le_iff.mpr ⟨by positivity, he⟩
    have hh := T.rms_lipschitz.dist_le_mul x (T.point U)
    rw [rms_point, Real.dist_eq, NNReal.coe_one, one_mul] at hh
    have hh' := abs_le.mp hh
    rw [abs_le]
    constructor <;> linarith only [hh'.1, hh'.2, hs, Real.sqrt_nonneg U.error,
      (lt_min_iff.mp hu).1, hε]
  by_contra hn
  have hp : 0 < |T.rms x| := abs_pos.mpr hn
  linarith only [hp, hb (|T.rms x| / 8) (by positivity)]

/-- The limit has zero optimal error exactly when every finite
initial coordinate test can be passed. -/
theorem exact_iff_passes : T.Exact x ↔ T.Passes x :=
  ⟨T.passes, T.exact_of_passes⟩

/-- The trace criterion in terms of coordinate observations alone. -/
theorem tests_criterion : Tendsto T.e atTop (𝓝 0) ↔ ∃ x : T.Limit, T.Passes x := by
  simp only [T.criterion, T.exact_iff_passes]

end Tower

end Mbl.TraceBasis
