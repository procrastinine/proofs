import Kpz.ThermalState.Embedding

/-!
# Thermodynamic limit of a local matrix

A fixed matrix is put between two margins of unused sites. A uniform
estimate for enlarging either margin gives a common limit for arbitrary
exhaustions and an explicit error in terms of the shorter margin.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows Kpz.Experiment
variable {o m r k t l l' r' : ℕ} {M β : ℝ}

theorem pad_nested (_ho : o + m ≤ n) (hk : k + r ≤ m) (A : Obs d r) :
    padL d 0 n o m (padL d 0 m k r A) = padL d 0 n (o+k) r A := by
  rw [← Bond.padL_shift 0 (o:ℤ) m k r A, padL_apply, padL_apply, emb_toMat, padL_apply,
    EL_of_mem (HL_mono (Iv_subset (by omega) (by omega)) (emb_mem _ A))]
  congr 2
  push_cast
  ring

theorem pad_before (A : Obs d m) : Before (o+m) (padL d 0 n o m A) := by
  intro i hi
  exact comm_toMat (emb_mem _ A) _ _ (by simp only [Iv, Set.mem_ofPred_eq]; omega)

theorem pad_after (A : Obs d m) : After o (padL d 0 n o m A) := by
  intro i hi
  exact comm_toMat (emb_mem _ A) _ _ (by simp only [Iv, Set.mem_ofPred_eq]; omega)

variable (η : Bond d) (β : ℝ)

theorem Buffer.eventually_small (B : Buffer M) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, C < ε * B.q^t := by
  have h := tendsto_pow_atTop_atTop_of_one_lt B.rate
  obtain ⟨t, ht⟩ := (h.eventually (eventually_gt_atTop (C/ε))).exists
  exact ⟨t, by rw [mul_comm]; exact (div_lt_iff₀ hε).mp ht⟩

/-! ### Windows in the state with a field -/

section Field

variable (f : One d) (A : Obs d (m+1))

/-- Expectation of a fixed matrix with `l` sites on the left and `r` on the right, with a field on all sites. -/
def fieldWindow (l r : ℕ) : ℂ := gibbs (fieldEnergy η β f (l+m+r)) 1 (padL d 0 (l+m+r+1) l (m+1) A)

theorem fieldWindow_eq {l r : ℕ} (he : l+m+r = n) :
    fieldWindow η β f A l r = gibbs (fieldEnergy η β f n) 1 (padL d 0 (n+1) l (m+1) A) := by
  subst n
  rfl

variable {f} (hf : η.Conserves f) (hh : fᴴ = f)
include hf hh

theorem fieldWindow_compare (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hl : 3*t + 2 ≤ l) (hr : 3*t + 1 ≤ r) (hl' : l ≤ l') (hr' : r ≤ r') :
    ‖fieldWindow η β f A l r - fieldWindow η β f A l' r'‖ * B.q^t ≤ 2 * B.change * ‖A‖ := by
  have ho : (l'-l) + (l+m+r+1) ≤ l'+m+r'+1 := by omega
  have hk : l + (m+1) ≤ l+m+r+1 := by omega
  have h := pad_nested ho hk A
  rw [Nat.sub_add_cancel hl'] at h
  have hc := compare_fields η hf hh B hβ ho _ _ h (pad_after _) (pad_before _) (by omega)
    (t := t) (by omega) (by omega)
  exact hc.trans (mul_le_mul_of_nonneg_left (norm_padL_le (by omega) 0 _)
    (mul_nonneg (by norm_num) B.change_pos.le))

theorem fieldWindow_cauchy : CauchySeq (fun i : ℕ => fieldWindow η β f A i i) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨t,ht⟩ := B.eventually_small (2 * B.change * ‖A‖) hε
  refine ⟨3*t+2, fun i hi => ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact lt_of_mul_lt_mul_right ((fieldWindow_compare η β A hf hh B le_rfl le_rfl
    (by omega) hi hi).trans_lt ht) (pow_nonneg B.qpos.le _)

omit hf hh in
variable (f) in
/-- Infinite-volume expectation of a local matrix in the state with a field. -/
def fieldValue := limUnder atTop (fun i : ℕ => fieldWindow η β f A i i)

theorem fieldWindow_tendsto : Tendsto (fun i : ℕ => fieldWindow η β f A i i) atTop (𝓝 (fieldValue η β f A)) := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (fieldWindow_cauchy η β A hf hh)
  rw [fieldValue, hz.limUnder_eq]
  exact hz

theorem fieldWindow_error (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hl : 3*t + 2 ≤ l) (hr : 3*t + 1 ≤ r) :
    ‖fieldWindow η β f A l r - fieldValue η β f A‖ * B.q^t ≤ 2 * B.change * ‖A‖ := by
  apply le_of_tendsto
    (((tendsto_const_nhds (x := fieldWindow η β f A l r)).sub (fieldWindow_tendsto η β A hf hh)).norm.mul_const _)
  filter_upwards [eventually_ge_atTop l, eventually_ge_atTop r] with i h₁ h₂
  exact fieldWindow_compare η β A hf hh B hβ hl hr h₁ h₂

theorem field_tendsto (g : ℕ → ℂ)
    (hg : ∀ c : ℕ, ∀ᶠ i in atTop, ∃ l r, c ≤ l ∧ c ≤ r ∧ g i = fieldWindow η β f A l r) :
    Tendsto g atTop (𝓝 (fieldValue η β f A)) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht⟩ := B.eventually_small (2 * B.change * ‖A‖) hε
  filter_upwards [hg (3*t+2)] with i hi
  obtain ⟨i₁,i₂,h₁,h₂,he⟩ := hi
  rw [he, dist_eq_norm]
  exact lt_of_mul_lt_mul_right
    ((fieldWindow_error η β A hf hh B le_rfl h₁ (by omega)).trans_lt ht) (pow_nonneg B.qpos.le _)

end Field

/-! ### Windows without a field -/

variable (A : Obs d (m+1))

/-- Expectation of a fixed matrix with `l` sites on the left and `r` on the right. -/
def openWindow (l r : ℕ) : ℂ := gibbs (η.HZ 0 (l+m+r+1)) β (padL d 0 (l+m+r+1) l (m+1) A)

theorem window_eq {l r : ℕ} (he : l+m+r = n) :
    openWindow η β A l r = gibbs (η.HZ 0 (n+1)) β (padL d 0 (n+1) l (m+1) A) := by
  subst n
  rfl

theorem fieldWindow_zero : fieldWindow η β 0 A = openWindow η β A := by
  funext l r
  rw [fieldWindow, fieldEnergy_zero, gibbs_scale, openWindow]

/-- Infinite-volume expectation of a local matrix. -/
def bulkValue := limUnder atTop (fun i : ℕ => openWindow η β A i i)

theorem fieldValue_zero : fieldValue η β 0 A = bulkValue η β A := by
  rw [fieldValue, fieldWindow_zero, bulkValue]

theorem window_compare (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hl : 3*t + 2 ≤ l) (hr : 3*t + 1 ≤ r) (hl' : l ≤ l') (hr' : r ≤ r') :
    ‖openWindow η β A l r - openWindow η β A l' r'‖ * B.q^t ≤ 2 * B.change * ‖A‖ := by
  rw [← fieldWindow_zero]
  exact fieldWindow_compare η β A (conserves_zero η) conjTranspose_zero B hβ hl hr hl' hr'

theorem window_tendsto : Tendsto (fun i : ℕ => openWindow η β A i i) atTop (𝓝 (bulkValue η β A)) := by
  rw [← fieldWindow_zero, ← fieldValue_zero]
  exact fieldWindow_tendsto η β A (conserves_zero η) conjTranspose_zero

theorem window_error (B : Buffer M) (hβ : correctionBound η β ≤ M)
    (hl : 3*t + 2 ≤ l) (hr : 3*t + 1 ≤ r) :
    ‖openWindow η β A l r - bulkValue η β A‖ * B.q^t ≤ 2 * B.change * ‖A‖ := by
  rw [← fieldWindow_zero, ← fieldValue_zero]
  exact fieldWindow_error η β A (conserves_zero η) conjTranspose_zero B hβ hl hr

theorem bulk_tendsto (f : ℕ → ℂ)
    (hf : ∀ c : ℕ, ∀ᶠ i in atTop, ∃ l r, c ≤ l ∧ c ≤ r ∧ f i = openWindow η β A l r) :
    Tendsto f atTop (𝓝 (bulkValue η β A)) := by
  rw [← fieldValue_zero]
  refine field_tendsto η β A (conserves_zero η) conjTranspose_zero f ?_
  rwa [fieldWindow_zero]

end Kpz.ThermalState
