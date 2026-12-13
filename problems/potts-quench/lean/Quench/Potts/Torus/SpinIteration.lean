module

public import Quench.Potts.Torus.SpinAxis

/-!
# From block estimates to a single spin at separated times

Both time arcs are shortened by the same amount. Their difference
therefore stays fixed throughout the recursion. The number of sites
in the spatial average is chosen so the remainder coefficient is
one eighth. This permits every exponent up to and including two.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Real RowSpectrum

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n N t s j L : ℕ} {l u V U W : ℝ} {P : Bulk l}

theorem scale_size (hL : 0 < L) (ht : 2*L ≤ t) :
    0 < t/(2*L) ∧ t/(2*L) ≤ t ∧
    L * (t/(2*L)) ≤ t-t/2 ∧ t+1 ≤ (4*L)*(t/(2*L)) := by
  have he : 0 < t/(2*L) := Nat.div_pos ht (by omega)
  have h₁ := Nat.mul_div_le t (2*L)
  have h₂ := Nat.mod_lt t (show 0 < 2*L by omega)
  have h₃ := Nat.mod_add_div t (2*L)
  have h₄ : 2*L ≤ 2*L * (t/(2*L)) := Nat.le_mul_of_pos_right _ he
  rw [mul_assoc] at h₁ h₃ h₄
  rw [mul_assoc]
  exact ⟨he,Nat.div_le_self _ _, by omega, by omega⟩

theorem size_change (N : ℕ) (hj : 0 < j) (hV : 0 ≤ V)
    (h : (t+1:ℕ) ≤ V*j) (hu : 0 ≤ u) :
    ((N:ℝ)/j)^u ≤ V^u * ((N:ℝ)/(t+1:ℕ))^u := by
  rw [← Real.mul_rpow hV (by positivity), ← mul_div_assoc]
  apply Real.rpow_le_rpow (by positivity) _ hu
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_right_comm V]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

theorem half_size (N : ℕ) (hu : 0 ≤ u) (hu' : u ≤ 2) (t : ℕ) :
    ((N:ℝ)/(t/2+1:ℕ))^u ≤ 4 * ((N:ℝ)/(t+1:ℕ))^u := by
  have he : (↑(t+1:ℕ):ℝ) ≤ 2 * (t/2+1:ℕ) := by
    exact_mod_cast (show t+1 ≤ 2*(t/2+1) by omega)
  refine (size_change N (by omega) (by norm_num) he hu).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu').trans_eq
    (by norm_num)

variable [NeZero n] (D : Calibrated C P)

include D

theorem axis_control (f : C → ℝ) (hL : 0 < L) (hp : phaseScale ≤ L)
    (hu : 0 ≤ u) (hu' : u ≤ 2) (hU : 0 ≤ U) (ht : t ≤ n)
    (h : ∀ a ≤ t, ∀ k : ℕ, 0 < k → k ≤ n → k ≤ a+1 →
      moment P f n (a+(s+a)) k ≤ U * ((N:ℝ)/k)^u) :
    axis P f n t (s+t) ≤
      2 * ((4*(L:ℝ))^u * U * ((N:ℝ)/(t+1:ℕ))^u) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have bound {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hkt : k ≤ t+1)
        (hs : t+1 ≤ 4*L*k) :
        moment P f n (t+(s+t)) k ≤
          (4*(L:ℝ))^u * U * ((N:ℝ)/(t+1:ℕ))^u := by
      have hs' : (↑(t+1:ℕ):ℝ) ≤ 4*L*k := by exact_mod_cast hs
      refine (h t le_rfl k hk hkn hkt).trans ?_
      exact (mul_le_mul_of_nonneg_left (size_change N hk (by positivity) hs' hu) hU).trans_eq
        (by ring)
    rcases lt_or_ge t (2*L) with hs|hs
    · refine (axis_one D f (show t ≤ s+t by omega)).trans
        ((bound one_pos (by have := NeZero.pos n;omega) (by omega) (by omega)).trans ?_)
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    obtain ⟨hk,hkt,hkd,htk⟩ := scale_size hL hs
    let d := t-t/2
    have h₁ : phaseScale * (t/(2*L):ℕ) ≤ d := by
      exact (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans
        (by exact_mod_cast hkd)
    have h₂ := axis_step D f (n := n) (t := t/2) (s := s+t/2)
      (show 0 < d by unfold d;omega) (by unfold d;omega)
      hk h₁ (by unfold d;omega) (by omega)
    rw [show s+t/2+d = s+t by unfold d;omega,show t/2+d = t by unfold d;omega] at h₂
    refine h₂.trans ?_
    conv_rhs => rw [two_mul]
    refine add_le_add (bound hk (hkt.trans ht) (by omega) htk) ?_
    have h₃ := ih (t/2) (by omega) (by omega) (fun a ha => h a (by omega))
    refine (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 1/8)).trans ?_
    have h₄ := mul_le_mul_of_nonneg_left (half_size N hu hu' t)
      (show 0 ≤ (4*(L:ℝ))^u * U by positivity)
    linarith

end Quench.Potts.SpinTorus
