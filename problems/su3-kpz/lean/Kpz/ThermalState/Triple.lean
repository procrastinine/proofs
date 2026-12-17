import Kpz.ThermalState.PairError

/-!
# Three separated centred insertions

In one dimension, among three centres with a sufficiently large
diameter there is a point separated from the other two on the same
side. The corresponding observable commutes with both others and
has zero mean, so ordinary two-block clustering suffices.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {i j k t : ℕ} {A D E : Obs d n}

/-- An observable near a particular site. We allow an extra site on
the right for observables on bonds. -/
structure Around (t i : ℕ) (X : Obs d n) : Prop where
  inside : i < n
  before : Before (i+t+2) X
  after : After (i-t) X

omit [NeZero d] in
theorem around_loc (t : ℕ) (i : Fin n) (q : One d) : Around t i.val (loc i q) :=
  ⟨i.isLt, (loc_before i q).weaken (by omega), (loc_after i q).weaken (by omega)⟩

theorem around_bond (η : Bond d) (t : ℕ) (j : Fin n) :
    Around t j.val (η.bondF 0 (n+1) j.val) := by
  refine ⟨by omega, ?_, ?_⟩
  all_goals intro i hi; exact η.comm_bondF 0 j.val i (by omega) (by omega)

omit [NeZero d] in
theorem Around.center (ha : Around t i A) (H : Obs d n) (β : ℝ) :
    Around t i (centered H β A) :=
  ⟨ha.inside, ha.before.centered _ _, ha.after.centered _ _⟩

omit [NeZero d] in
theorem Around.product_before (hd : Around t j D) (he : Around t k E) :
    Before (max j k+t+2) (D*E) :=
  (hd.before.weaken (by omega)).mul (he.before.weaken (by omega))

omit [NeZero d] in
theorem Around.product_after (hd : Around t j D) (he : Around t k E) :
    After (min j k-t) (D*E) :=
  (hd.after.weaken (by omega)).mul (he.after.weaken (by omega))

/-- A single centre with a gap to both other centres on its left or right. -/
def Isolated (t i j k : ℕ) :=
  i + 4*t + 3 ≤ min j k ∨ max j k + 4*t + 3 ≤ i

theorem isolated_exists (hg : min i (min j k) + 8*t + 6 ≤ max i (max j k)) :
    Isolated t i j k ∨ Isolated t j i k ∨ Isolated t k i j := by
  unfold Isolated
  omega

theorem isolated_comm (ha : Around t i A) (hd : Around t j D) (hg : Isolated t i j k) :
    Commute A D := by
  rcases hg with h|h
  · exact commute_separate ha.before (hd.after.weaken (by omega))
  · exact (commute_separate hd.before (ha.after.weaken (by omega))).symm

theorem isolated_comm_both (ha : Around t i A) (hd : Around t j D) (he : Around t k E)
    (hg : Isolated t i j k) : Commute A (D*E) := by
  rcases hg with h|h
  · exact commute_separate ha.before ((hd.product_after he).weaken (by omega))
  · exact (commute_separate (hd.product_before he) (ha.after.weaken (by omega))).symm

variable {M β : ℝ} {η : Bond d} {A D E : Obs d (n+1)} (B : Buffer M)
  (hβ : correctionBound η β ≤ M)

theorem herm_HZ (η : Bond d) (n : ℕ) : (η.HZ 0 (n+1))ᴴ = η.HZ 0 (n+1) := by
  rw [HZ_all]
  exact bondEnergy_herm _ _

theorem zero_center (η : Bond d) (β : ℝ) (X : Obs d (n+1)) :
    gibbs (η.HZ 0 (n+1)) β (centered (η.HZ 0 (n+1)) β X) = 0 := by
  rw [centered, gibbs_sub, gibbs_smul, gibbs_one _ _ (herm_HZ η n), mul_one, sub_self]

include hβ

theorem two_block (ha : Before i A) (hd : After j D) (hj : j ≤ n+1)
    (hg : i+2*t+1 ≤ j) :
    ‖connected (η.HZ 0 (n+1)) β A D‖ * B.q^t ≤ B.coeff * ‖A‖ * ‖D‖ := by
  rw [HZ_all]
  exact finite_decay η univ B (half_correction hβ) ha hd hj (Or.inr hg)

theorem isolate_first (ha : Around t i A) (hd : Around t j D) (he : Around t k E)
    (hg : Isolated t i j k) (hz : gibbs (η.HZ 0 (n+1)) β A = 0) :
    ‖gibbs (η.HZ 0 (n+1)) β (A * (D*E))‖ * B.q^t ≤ B.coeff * ‖A‖ * ‖D‖ * ‖E‖ := by
  have hc := B.coeff_pos
  have hh : ‖connected (η.HZ 0 (n+1)) β A (D*E)‖ * B.q^t ≤ B.coeff * ‖A‖ * ‖D*E‖ := by
    rcases hg with h|h
    · exact two_block B hβ ha.before (hd.product_after he)
        (by have := hd.inside; omega) (by omega)
    · rw [connected_swap _ _ (isolated_comm_both ha hd he (Or.inr h)), mul_right_comm B.coeff]
      exact two_block B hβ (hd.product_before he) ha.after
        (by have := ha.inside; omega) (by omega)
  rw [connected, hz, zero_mul, sub_zero] at hh
  rw [mul_assoc _ ‖D‖]
  exact hh.trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity))

theorem triple_decay (ha : Around t i A) (hd : Around t j D) (he : Around t k E)
    (hg : t = 0 ∨ min i (min j k) + 8*t + 6 ≤ max i (max j k))
    (hz : gibbs (η.HZ 0 (n+1)) β A = 0) (hz' : gibbs (η.HZ 0 (n+1)) β D = 0)
    (hz'' : gibbs (η.HZ 0 (n+1)) β E = 0) :
    ‖gibbs (η.HZ 0 (n+1)) β (A * (D*E))‖ * B.q^t ≤ B.coeff * ‖A‖ * ‖D‖ * ‖E‖ := by
  rcases hg with h|h
  · rw [h, pow_zero, mul_one]
    have hh : 1 ≤ B.coeff := by linarith [B.two_le]
    refine (norm_gibbs_le _ _ _ (herm_HZ η n)).trans ((norm_mul_le _ _).trans ?_)
    rw [mul_assoc _ ‖D‖, mul_assoc B.coeff]
    exact (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) hh)
  rcases isolated_exists h with h₁|h₂|h₃
  · exact isolate_first B hβ ha hd he h₁ hz
  · rw [← Matrix.mul_assoc, (isolated_comm hd ha h₂).symm.eq, Matrix.mul_assoc,
      mul_right_comm B.coeff ‖A‖]
    exact isolate_first B hβ hd ha he h₂ hz'
  · rw [← Matrix.mul_assoc, (isolated_comm_both he ha hd h₃).symm.eq,
      mul_right_comm _ ‖D‖, mul_right_comm B.coeff ‖A‖]
    exact isolate_first B hβ he ha hd h₃ hz''

end Kpz.ThermalState
