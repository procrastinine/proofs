module

public import Squeezing.GraphCostProtocol

@[expose] public section

/-!
# Squeezing with separate errors in spin length and angular velocity
-/

noncomputable section
namespace Squeezing.GraphCost
open ChainOperators Conjecture Mixed MixedNoise OAT CubicTime PairNoise
open Filter
open scoped Topology
open scoped InnerProductSpace

variable {n : ℕ} {N : ℕ} {a κ R s : ℝ} {ρ : Op (n+2)}

open Velocity Parity
variable {C t E : ℝ}

/-- The error in the angle of the collective spin accumulates with time.
The contrast can also lose a fixed amount through changes in the spin length. -/
theorem angular_transfer {H : Op (n+2)} (hH : H.toLinearMap.IsSymmetric)
    (hc : Commute H (jz (n+2))) (hp : ∀ v, allX (n+2) (H v) = H (allX (n+2) v))
    (ha : a ≠ 0) (ht : 0 ≤ t)
    (hx : |magnetization (quench H t) - magnetization (quench (ideal (n+2) a) t)| ≤
      2*C*(E/Real.sqrt (particles n) + t*E/particles n))
    (hy : Action H a (C*E) t (jy (n+2))) :
    Transfer (quench H t) (a*t/2) (4*(C*E)/|a|) (|a|/2) := by
  refine transfer_contrast hH hc hp ha hy (hx.trans_eq ?_)
  have he : |a|/2 * (4*(C*E)/|a|) = 2*C*E := by
    field_simp
    ring
  rw [abs_of_nonneg ht,←mul_div_assoc,he]
  ring

theorem angular_contrast {H : Op (n+2)} (a : ℝ) (hC : 0 ≤ C)
    (hr : R / Real.sqrt (particles n) ≤ E)
    (hx : ‖(translate H (jx (n+2)) t - translate (ideal (n+2) a) (jx (n+2)) t)
      (plusX (n+2))‖ ≤ C*(R+t*E)) :
    |magnetization (quench H t) - magnetization (quench (ideal (n+2) a) t)| ≤
      2*C*(E/Real.sqrt (particles n) + t*E/particles n) := by
  have hn := size_pos n
  have he : R/particles n ≤ E/Real.sqrt (particles n) := by
    have hh := div_le_div_of_nonneg_right hr (Real.sqrt_nonneg (particles n))
    rw [div_div,←sq,Real.sq_sqrt hn.le] at hh
    exact hh
  refine (contrast_distance H _ t).trans
    ((mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)/((n+2:ℕ):ℝ))).trans ?_)
  rw [show ((n+2:ℕ):ℝ) = particles n by rw [particles]; push_cast; rfl]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (add_le_add_left he (t*E/particles n)) (by positivity : 0 ≤ 2*C))
  ring

section Sequences
variable {m : ℕ → ℕ} {F : ℕ → ℝ}

theorem Small.const_mul (h : Small m F) (C : ℝ) : Small m (fun k => C*F k) := by
  have hh := (show Tendsto _ _ _ from h).const_mul C
  rw [mul_zero] at hh
  exact hh.congr fun _ => (mul_div_assoc _ _ _).symm

theorem Sharp.const_mul (h : Sharp m F) (C : ℝ) : Sharp m (fun k => C*F k) := by
  have hh := (show Tendsto _ _ _ from h).const_mul C
  rw [mul_zero] at hh
  exact hh.congr fun _ => (mul_div_assoc _ _ _).symm

theorem Critical.const_mul (h : Critical m F) (C : ℝ) : Critical m (fun k => C*F k) := by
  obtain ⟨D,hD,hh⟩ := h
  refine ⟨|C| * D+1,by positivity,?_⟩
  filter_upwards [hh] with k hk
  rw [abs_mul,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hk (abs_nonneg C)).trans (le_add_of_nonneg_right zero_le_one)

theorem angular_protocol {H : ∀ k, Op (m k+2)} (hn : Tendsto m atTop atTop)
    (ha : a ≠ 0) (hE : Small m F)
    (hH : ∀ᶠ k in atTop, (H k).toLinearMap.IsSymmetric)
    (hc : ∀ᶠ k in atTop, Commute (H k) (jz (m k+2)))
    (hp : ∀ᶠ k in atTop, ∀ v, allX (m k+2) (H k v) = H k (allX (m k+2) v))
    (hb : ∀ᶠ k in atTop, ∀ t : ℝ, 0 ≤ t →
      |magnetization (quench (H k) t) - magnetization (quench (ideal (m k+2) a) t)| ≤
        2*C*(F k/Real.sqrt (particles (m k)) + t*F k/particles (m k)) ∧
      Action (H k) a (C*F k) t (jy (m k+2))) :
    Family (n:=m) (fun k => quench (H k)) a (fun k => 4*(C*F k)/|a|) (|a|/2) := by
  refine ⟨hn,ha,?_,(hE.const_mul C).rescale a⟩
  filter_upwards [hH,hc,hp,hb] with k hk hq hu hv t ht
  exact angular_transfer hk hq hu ha ht (hv t ht).1 (hv t ht).2

end Sequences

end Squeezing.GraphCost
