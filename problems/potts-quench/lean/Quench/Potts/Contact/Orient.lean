module

public import Quench.Potts.Contact.Rectangles
public import Quench.Potts.Contact.Limit
public import Quench.Potts.Contact.Propagation

/-!
# The four lengths through a fixed circumference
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

local notation "η" => (4/15:ℝ)
local notation "γ₀" => (26/25:ℝ)
local notation "ρ" => (29/30:ℝ)
local notation "κ" => (58/75:ℝ)
local notation "k" => (4/3:ℝ)

theorem scale_mul (ha : 0 < α) (n : ℤ) : scale α n < scale α n*k := by
  linarith [scale_pos ha n]

theorem scale_second (n : ℤ) : scale α (n+2) = scale α n*(16/9) := by
  rw [show n+2 = n+1+1 by ring,consecutive,consecutive]
  ring

theorem scale_previous (n : ℤ) : scale α (n-1) = scale α n*(3/4) := by
  have h := consecutive (a := α) (n-1)
  rw [sub_add_cancel] at h
  linarith

theorem scale_twice (n : ℤ) : scale α (n-2) = scale α n*(9/16) := by
  have h := scale_second (α := α) (n-2)
  rw [sub_add_cancel] at h
  linarith

theorem ratio_mult (hn : Tendsto N atTop atTop) (hp : 0 < p) (h : 0 < r) :
    Ratio atTop (fun i => width (p*r) (N i)) (fun i => width p (N i)) r := by
  have hx := width_relative hn (mul_pos hp h) hp
  rwa [mul_div_cancel_left₀ _ hp.ne'] at hx

theorem test_mult (x : ℝ) (b f g u v : ℝ) :
    x*test b f g u v = test b (x*f) (x*g) (x*u) (x*v) := by unfold test;ring

theorem four (hN : Tendsto N atTop atTop) (ha : 0 < α)
    (f : Colour → ℝ) (hb : Range b) (n : ℤ) :
    ∀ᶠ z in family,
      0 ≤ test b (block f N (scale α n) (scale α (n+1)) z)
        (block f N (scale α (n-1)) (scale α n) z)
        (block f N (scale α n) (scale α (n+2)) z)
        (block f N (scale α (n-2)) (scale α n) z) := by
  let p := scale α n
  have hp := scale_pos ha n
  have hr := rectangles hb (width_large hN hp)
    (ratio_mult hN hp (by norm_num : (0:ℝ) < 4/3))
    (ratio_mult hN hp (by norm_num : (0:ℝ) < 3/4))
    (ratio_mult hN hp (by norm_num : (0:ℝ) < 16/9))
    (ratio_mult hN hp (by norm_num : (0:ℝ) < 9/16))
  have ht : 0 < p*(9/16) := mul_pos hp (by norm_num)
  apply eventually_family
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with δ hδ hd
  have hδ' : 0 < δ := hδ
  have hd' : δ < p*(9/16) := hd
  have h₁ : δ ≤ p := by linarith
  have h₂ : δ ≤ p*(3/4) := by linarith
  filter_upwards [hr,(width_large hN hδ').eventually (eventually_gt_atTop 0),
    hN.eventually (eventually_gt_atTop 0)] with i hi hj hi'
  have hw : 0 ≤ ceiling f γ₀ (N i) :=
    (meanSpin_nonneg calibrated f _).trans (mean_le_ceiling f _ hi')
  have hv := hi f _ (width_le hd'.le (N i))
  have hu := mul_nonneg (div_nonneg (rpow_nonneg hδ'.le η) hw) hv
  rw [test_mult] at hu
  simp only [block,consecutive,scale_previous,scale_second,scale_twice]
  rw [moment_swap _ f hj (width_le h₂ _) (width_le h₁ _),
    moment_swap _ f hj (width_le hd'.le _) (width_le h₁ _)]
  exact hu

theorem limit_four (h : Data f N U) (ha : 0 < α) (hb : Range b) (n : ℤ) :
    0 ≤ test b (limit f N (scale α n) (scale α (n+1)))
      (limit f N (scale α (n-1)) (scale α n))
      (limit f N (scale α n) (scale α (n+2)))
      (limit f N (scale α (n-2)) (scale α n)) := by
  have h₀ := scale_pos ha n
  have h₁ := h.converges h₀ (smaller ha n) (by rw [consecutive];linarith)
  have h₂ := h.converges (scale_pos ha (n-1)) (q := scale α n)
    (by rw [scale_previous];linarith) (by rw [scale_previous];linarith)
  have h₃ := h.converges h₀ (q := scale α (n+2)) (by rw [scale_second];linarith)
    (by rw [scale_second];linarith)
  have h₄ := h.converges (scale_pos ha (n-2)) (q := scale α n)
    (by rw [scale_twice];linarith) (by rw [scale_twice];linarith)
  exact ge_of_tendsto ((((h₁.const_mul (0.9996*b^3)).sub (h₂.const_mul b)).sub
    (h₃.const_mul (0.44*b^4))).add (h₄.const_mul 0.44)) (four h.sizes ha f hb n)

end Quench.Potts.Contact
end
