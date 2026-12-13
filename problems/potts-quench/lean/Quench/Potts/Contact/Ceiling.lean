module

public import Quench.Potts.Contact.Round
public import Quench.Three.Spin.Ceiling

/-!
# The common spin normalization at comparable circumferences
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

open SpinTorus Three Three.Magnetic FK
open scoped Classical

variable {n m j : ℕ} {α γ δ K U c c₀ p q σ : ℝ} {N : ℕ → ℕ} {f : Colour → ℝ}

theorem ceiling_mono (f : Colour → ℝ) (γ : ℝ) (hm : 0 < m) (hn : m ≤ n) :
    ceiling f γ m * (m:ℝ)^γ ≤ ceiling f γ n * (n:ℝ)^γ := by
  rw [ceiling_mul f γ hm]
  exact Finset.sup'_le _ _ fun j hj =>
    scale_le_ceiling f γ (hm.trans_le hn) ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hn)

theorem ceiling_compare (f : Colour → ℝ) (γ : ℝ) (hm : 0 < m) (hn : m ≤ n) :
    ceiling f γ m ≤ ((n:ℝ)/m)^γ * ceiling f γ n := by
  rw [div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),mul_comm ((n:ℝ)^γ)]
  exact ceiling_mono f γ hm hn

theorem larger (f : Colour → ℝ) (hg : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 0 < m → m ≤ n → (n:ℝ) ≤ b*m →
      ceiling f γ n ≤ C*ceiling f γ m := by
  obtain ⟨W,hw,h⟩ := power (ζ := 1) (by linarith [pi_lt_d2])
  let C := max 1 (W*b^(1+γ))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C,one_pos.trans_le hC,?_⟩
  intro m n hm hn hu
  have h₀ : 0 ≤ ceiling f γ m :=
    (meanSpin_nonneg calibrated _ _).trans (mean_le_ceiling _ _ hm)
  have h₁ : (m:ℝ)^γ ≤ (n:ℝ)^γ := rpow_le_rpow (by positivity) (by exact_mod_cast hn) hg
  have hn' := hm.trans_le hn
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (n:ℝ)^γ by positivity)
  rw [ceiling_mul f γ hn']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (zero_le_one.trans hC) h₀))
  rw [mul_assoc]
  refine Finset.sup'_le _ _ fun i hi => ?_
  rcases le_total i m with hle|hle
  · exact (scale_le_ceiling f γ hm hle).trans (le_mul_of_one_le_left (by positivity) hC)
  have hx := (h f).growth calibrated
  have hi' := (Nat.cast_le.mpr (show i ≤ n by exact Nat.le_of_lt_succ (mem_range.mp hi))).trans hu
  refine (hx.between hw.le (meanSpin_nonneg calibrated f)
    (show 0 ≤ 1+γ by linarith) hm hle hi').trans ?_
  exact mul_le_mul (le_max_right _ _) (scale_le_ceiling f γ hm le_rfl)
    (mul_nonneg (by positivity) (meanSpin_nonneg calibrated f m)) (zero_le_one.trans hC)

theorem ceilings (f : Colour → ℝ) (hN : Tendsto N atTop atTop) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ceiling f (26/25) (width p (N i)) ≤
      C * ceiling f (26/25) (N i) := by
  rcases le_total p 1 with hu|hu
  · refine ⟨(2/p)^(26/25:ℝ),by positivity,?_⟩
    have hr := (width_ratio hN hp : Tendsto _ _ _)
    filter_upwards [hN.eventually (eventually_gt_atTop 0),
      (width_large hN hp).eventually (eventually_gt_atTop 0),
      hr.eventually (le_mem_nhds (half_lt_self hp))] with i hi hw hr
    have hn : width p (N i) ≤ N i := (width_le hu _).trans_eq (width_one _)
    have h₁ : (N i:ℝ) / width p (N i) ≤ 2/p := by
      rw [div_le_div_iff₀ (by positivity) hp]
      rw [le_div_iff₀ (by positivity)] at hr
      nlinarith
    exact (ceiling_compare f _ hw hn).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h₁ (by norm_num))
        ((meanSpin_nonneg calibrated _ _).trans (mean_le_ceiling _ _ hi)))
  obtain ⟨C,hc,h⟩ := larger (b := p) f (by norm_num : (0:ℝ) ≤ 26/25)
  refine ⟨C,hc,(hN.eventually (eventually_gt_atTop 0)).mono fun i hi => ?_⟩
  exact h _ _ hi ((width_one (N i)).symm.le.trans (width_le hu _)) (Nat.floor_le (by positivity))

end Quench.Potts.Contact
end
