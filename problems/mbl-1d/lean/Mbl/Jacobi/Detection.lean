module

public import Mbl.Jacobi.RowRecovery
public import Mbl.Jacobi.RowTest

/-!
# A local spectral response must be large

The deterministic frequency test uses a product separation at the
eigenvalues, a cross-spectrum gap between two principal restrictions,
and a pair of modes visible at the selected sites. It does not assume
lower bounds on the hopping amplitudes outside the selected interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi.Modes

variable {n : ℕ} {A : Chain n} {x y q : ℕ} {M L D U b w V : ℝ}
    {R : Type*} [CommRing R] [Algebra ℝ R] {s : Finset ℝ}
    {d : Fin n → ℝ} (S : Modes A) (P : Poles S.e d R)

/-- Explicit inverse lower bound for the scalar and entry response
test, for an alphabet of size m. -/
def detectionCost (m n q : ℕ) (M L D U w V : ℝ) :=
  1 + (rowCost m n q (3*M) L w V * recoveryCost n q M U ^ q) ^ 2 *
    exteriorCost n q M L (gapCost n (3*M) L) D

lemma separated (hM : Bounded A M) (hL : 0 ≤ L) (h : ∀ a, 1 ≤ L * |S.separation a|) :
    Hermite.Separated S.e (3*M) L :=
  ⟨mul_nonneg (by norm_num) (zero_le_one.trans hM.one), hL, S.energy_bound hM, h⟩

theorem response_test (hM : Bounded A M) (hL : 0 ≤ L)
    (h : ∀ a, 1 ≤ L * |S.separation a|) (hD : 0 ≤ D) (hd : ∀ a, |d a| ≤ D)
    (hu : 0 ≤ U) (hgap : A.WindowGap (above n x) (below n y) U)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ n)
    (hw : 0 ≤ w) (hv : 0 ≤ V)
    (hs : ∀ i, d i ∈ s) (hspan : ∀ i, ∀ a ∈ s, |d i - a| ≤ w)
    (hvis : Hermite.Visible d (fun i => S.projection x y i ^ 2) s V)
    (hq : q + 2 = 2 * s.card) (hb : 0 ≤ b)
    (ht : ∀ k < q, (S.full P).Tested P.L x y k b) :
    1 < detectionCost s.card n q M L D U w V * b := by
  have : NeZero n := ⟨by omega⟩
  have hs' := S.separated hM hL h
  have hg := hs'.gap
  rw [Fintype.card_fin] at hg
  let E := exteriorCost n q M L (gapCost n (3*M) L) D
  have he : 1 ≤ E := exteriorCost_one hM.one hL hg.nonneg hD
  have he' : 0 ≤ E := zero_le_one.trans he
  have hu' := recoveryCost_one n q (zero_le_one.trans hM.one) hu
  by_cases hb' : b ≤ 1
  · have ha := fun k hk => S.boundary P hM hL h hg hD hd hx hxy.le hy hk hb hb' (ht k hk)
    have hr : ∀ k < q, ∀ j, 1 ≤ j → j ≤ n →
        |S.rowMoment P x y k j| ≤ recoveryCost n q M U ^ q * Real.sqrt (E*b) :=
      Green.row_recovery hM hu (P := S.full P) rfl hx hxy hgap (Real.sqrt_nonneg _) ha
    have htest := S.row_test P hs' hw hv hs hspan hvis hq
      (mul_nonneg (pow_nonneg (zero_le_one.trans hu') _) (Real.sqrt_nonneg _)) hr
    rw [← mul_assoc] at htest
    have hh := one_lt_pow₀ htest (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg he' hb), ← mul_assoc] at hh
    exact hh.trans_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hb)
  · have hc : 1 ≤ detectionCost s.card n q M L D U w V :=
      le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) he')
    exact (lt_of_not_ge hb').trans_le (le_mul_of_one_le_left hb hc)

end Mbl.Jacobi.Modes
