module

public import Quench.Three.FirstWindow
public import Quench.Potts.Rectangles.TorusBalance

/-!
# Determination of the first multiplicity by two shapes of rectangle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

variable (S : RowSpectrum C n) {x₀ x₁ b₀ : ℝ}

open ThermalTest

include D in
theorem Calibrated.small_diff :
    smallDiff (torusValue C l) n = ∑ i, first (S.scaled P i) := by
  rw [smallDiff,D.torus_sum S,D.torus_sum S,← sum_sub_distrib]
  rfl

include D in
theorem Calibrated.large_diff :
    largeDiff (torusValue C l) n = ∑ i, second (S.scaled P i) := by
  rw [largeDiff,D.small_diff S,D.torus_sum S,D.torus_sum S,mul_sum,← sum_sub_distrib,
    ← sum_sub_distrib]
  rfl

include D in
/-- Beyond the two limiting energies below 4.6 there is no restriction
on the other levels in this multiplicity argument. -/
theorem TorusBound.doublet (H : TorusBound C P)
    (I : Isolated C P (-(2*π/15)) (2*π/15) 4.6) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ S : RowSpectrum C n, S.lowCount P 4.6 = 2 := by
  obtain ⟨m,hm⟩ := I.stable D (H.bounded_heat D)
  have hu : m ≤ 2 := by
    by_contra! h
    have h₃ : (3:ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
    apply H.first_balance D (ε := 0.09) (by norm_num)
    have h₀ : -0.451 < first (-(2*π/15)) := by linarith [vacuum_bounds.1]
    have h₁ : 0.183 < first (2*π/15) := by linarith [low_bounds.1]
    filter_upwards [hm,I.compare D first_continuous h₀ h₁
      (fun x hx => first_nonneg (by linarith))] with n hn hk
    intro he
    obtain ⟨S⟩ := row_spectrum C n
    rw [D.small_diff S]
    apply le_trans _ (hk he S)
    rw [hn he S]
    linarith
  have hl : 2 ≤ m := by
    by_contra! h
    have h₁ : (m:ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
    apply H.second_balance D (ε := 0.0002) (by norm_num)
    have h₀ : 0.1044 < second (-(2*π/15)) := by linarith [vacuum_bounds.2]
    have hx : -0.1041 < second (2*π/15) := by linarith [low_bounds.2]
    filter_upwards [hm,I.compare D second_continuous h₀ hx
      (fun _ h => second_nonneg h)] with n hn hk
    intro he
    obtain ⟨S⟩ := row_spectrum C n
    rw [D.large_diff S]
    apply le_trans _ (hk he S)
    rw [hn he S]
    linarith
  rwa [le_antisymm hu hl] at hm

namespace Three

open Spectral

theorem isolated : Isolated Colour normalization (-(2*π/15)) (2*π/15) 4.6 := by
  refine ⟨by linarith [pi_lt_four],?_,?_⟩
  · simpa only [neg_mul,neg_neg] using vacuum_limit.neg
  intro ε he
  filter_upwards [first_window ε he] with n hn
  exact fun _ L hl h' => (hn L hl).resolve_right h'.not_ge

/-- This is a count in a simultaneous basis of the entire configuration
space. No restriction on momentum or global colour charge is imposed. -/
theorem doublet : ∀ᶠ n : ℕ in atTop, Even n → ∀ S : RowSpectrum Colour n,
    S.lowCount normalization 4.6 = 2 := by
  obtain ⟨H⟩ := torus
  exact H.doublet calibrated isolated

end Three

end Quench.Potts
end
