module

public import Quench.Three.Weak.BulkGap

/-!
# A thermal bound for the error outside the real-time cone
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Kubo Matrix Spectral SpinTorus Real
open scoped Classical Matrix.Norms.Operator

variable {N n : ℕ} {β R M b K s : ℝ} {f : Colour → ℝ} {g : Fin n → Colour → ℝ}

local notation "X" => (Fin n → Colour)

open Spatial
variable {B U Z : ℕ → ℝ} {k W L : ℕ → ℕ} {T z : ℝ} {a : Colour → ℝ}

theorem amplitude_lower (hβ : Tendsto B atTop atTop) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in atTop,
      d / (thermalRing (B i) : ℝ) ≤ fieldAmplitude (B i) := by
  obtain ⟨d,hd,h⟩ := field_scale hβ
  obtain ⟨c,hc,h'⟩ := spin_lower standard_centred standard_unit (by norm_num : (29:ℝ)/30 < 2)
  refine ⟨d*√c,by positivity,?_⟩
  filter_upwards [h] with i hi
  refine le_trans ?_ hi.2
  have hn := NeZero.pos (thermalRing (B i))
  have h₁ := h' _ hn
  rw [rpow_two] at h₁
  have h₂ := sqrt_le_sqrt h₁
  rw [sqrt_div hc.le,sqrt_sq (by positivity)] at h₂
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h₂ hd.le

private theorem radius_lower {n k d : ℕ} (hn : 4 ≤ n) (hk : 4*d+4 ≤ k) :
    d*n+k ≤ Slab.radius (k*n) := by
  unfold Slab.radius
  have h₁ := Nat.mul_le_mul_right n hk
  have h₂ := Nat.mul_le_mul_left k hn
  rw [Nat.add_mul, Nat.mul_assoc] at h₁
  omega

private theorem leakage_le {n k d : ℕ} {C b u : ℝ} (hn : 4 ≤ n) (hk : 4*d+4 ≤ k)
    (hd : exp C ≤ 2^d) (he : |b| * 6 + 16*q Colour*|u| ≤ n*C) :
    Slab.leakage (q Colour) 6 b u (k*n) ≤ (1/2)^k := by
  have h₀ : |b| * 6 * exp (16*q Colour*|u|) ≤ 2^(d*n) := by
    refine (mul_le_mul_of_nonneg_right
      (show |b| * 6 ≤ exp (|b| * 6) by linarith [add_one_le_exp (|b| * 6)]) (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine (exp_le_exp.mpr he).trans ?_
    rw [exp_nat_mul,pow_mul]
    exact pow_le_pow_left₀ (exp_pos C).le hd _
  rw [Slab.leakage,show |b| * (6*(1/2:ℝ)^Slab.radius (k*n)*exp (16*q Colour*|u|)) =
      (|b| * 6*exp (16*q Colour*|u|)) * (1/2)^Slab.radius (k*n) by ring]
  refine (mul_le_mul h₀ (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (radius_lower hn hk))
    (by positivity) (by positivity)).trans_eq ?_
  rw [pow_add,← mul_assoc,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul]

/-- For a bounded set of scaled times the required number of blocks
is independent of the temperature, detector and scaled field. -/
theorem thermal_leakage (hβ : Tendsto B atTop atTop) (T : ℝ) (hT : 0 ≤ T) :
    ∃ j : ℕ, 0 < j ∧ ∀ᶠ i in atTop,
      ∀ n : ℕ, thermalRing (B i) ≤ n → velocity ell * B i ≤ n →
      ∀ k : ℕ, j ≤ k → ∀ u : ℝ, |u| ≤ T →
      Slab.leakage (q Colour) 6 (fieldAmplitude (B i))⁻¹ (B i*u/(2*π)) (k*n) ≤ (1/2)^k := by
  obtain ⟨d,hd,h⟩ := amplitude_lower hβ
  let C := 6/d + 16*q Colour*(T/(2*π*velocity ell))
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (exp C) (by norm_num : (1:ℝ) < 2)
  refine ⟨4*e+4,by omega,?_⟩
  filter_upwards [h,hβ.eventually (eventually_gt_atTop 0),
    (ring_length hβ).eventually (eventually_ge_atTop 4)] with i hi hp hn
  intro n h₁ h₂ k hk u hu
  refine leakage_le (hn.trans h₁) hk he.le ?_
  let N := thermalRing (B i)
  have hN := NeZero.pos N
  have hb : 0 < fieldAmplitude (B i) :=
    lt_of_lt_of_le (by positivity : 0 < d/(N:ℝ)) hi
  have h₃ : |(fieldAmplitude (B i))⁻¹| ≤ n/d := by
    rw [abs_of_pos (by positivity)]
    refine (one_div_le_one_div_of_le (by positivity : 0 < d/(N:ℝ)) hi |>.trans ?_) |>.trans' ?_
    · rw [one_div,inv_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h₁) hd.le
    · rw [one_div]
  have hv := speed_pos
  have hq : 0 ≤ q Colour := Nat.cast_nonneg _
  have h₄ : |B i*u/(2*π)| ≤ n*(T/(2*π*velocity ell)) := by
    rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by positivity : 0 < 2*π)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp.le)
      (by positivity : 0 ≤ 2*π)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ T/(2*π*velocity ell)))
    exact le_of_eq (by field_simp)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right h₃ (by norm_num : (0:ℝ) ≤ 6))
    (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 16*q Colour))) ?_
  unfold C
  exact le_of_eq (by ring)

end Quench.Potts.Three.Magnetic
end
