import Kpz.ThermalRegister.CurrentPhase

/-!
# Uniform estimates on the rapidity scale

The same band controls both the phase variation of the generator
and the boundary error in the local response.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}
open Kpz.Profile (normalizedHS normalizedHS_nonneg)
open Kpz.ThermalCurrent.Quadratic
variable {s : ℕ} {h₀ u : ℝ} {W : Obs d n} {P : Quadratic V α s h₀}
    {Q ρ : Mat α} {L : Law} {z : ℂ}


namespace Band

variable {r Λ k b C l M a : ℝ} (hΛ : 1 ≤ Λ) (hr : 1 ≤ r) (hk : |k| * (Λ*r)^2 ≤ 1)

include hΛ hr hk

lemma bound : |k| * r * Λ^2 ≤ 1 := by
  rw [mul_pow] at hk
  calc
    _ = |k| * (Λ^2*r) := by ring
    _ ≤ |k| * (Λ^2*r^2) := by
      have : r ≤ r^2 := by nlinarith
      gcongr
    _ ≤ _ := hk

lemma bound' : |k| * r * Λ ≤ 1 :=
  (mul_le_mul_of_nonneg_left (show Λ ≤ Λ^2 by nlinarith)
    (mul_nonneg (abs_nonneg _) (zero_le_one.trans hr))).trans (bound hΛ hr hk)

lemma small : |k| * r ≤ 1 :=
  (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (zero_le_one.trans hr)) hΛ).trans
    (bound' hΛ hr hk)

lemma local_bound (hb : 0 ≤ b) (hc : 0 ≤ C) :
    2 * (b*r^2*Λ^3) * (C * ((r⁻¹)^2*(r/(Λ*r))^3 + |k| *r⁻¹*(r/(Λ*r))^2)) ≤
      4*b*C := by
  have hl : 0 < Λ := zero_lt_one.trans_le hΛ
  have hs : 0 < r := zero_lt_one.trans_le hr
  calc
    _ = 2*b*C*(1+ |k| * r * Λ) := by field_simp
    _ ≤ 2*b*C*(1+1) := by gcongr; exact bound' hΛ hr hk
    _ = _ := by ring

lemma local_response (hb : 0 ≤ b) (hc : 0 ≤ C) (hm : 0 ≤ M) :
    b*r * Λ^3 * (C * ((r⁻¹)^2*(r/(Λ*r))^4 + |k| *r⁻¹*(r/(Λ*r))^2) * (r*M)) ≤
      2*b*C*M/Λ := by
  have hl : 0 < Λ := zero_lt_one.trans_le hΛ
  have hs : 0 < r := zero_lt_one.trans_le hr
  calc
    _ = b*C*M/Λ*(1+|k| *r*Λ^2) := by field_simp
    _ ≤ b*C*M/Λ*(1+1) := by gcongr; exact bound hΛ hr hk
    _ = _ := by ring

omit hΛ hr hk in
lemma spin (hΛ : 0 < Λ) (hr : 0 < r) (C M : ℝ) :
    2*r⁻¹ * ((Λ*r)^2*C*r⁻¹*(r/(Λ*r))^3*M) = 2*C*M/Λ := by field_simp

omit hk in
lemma source (hsize : Λ^2 ≤ r) (hc : 0 ≤ C) (hm : 0 ≤ M) :
    2*(C/r)*M ≤ 2*C*M/Λ := by
  have hl : 0 < Λ := zero_lt_one.trans_le hΛ
  have hs : 0 < r := zero_lt_one.trans_le hr
  rw [show 2*(C/r)*M = 2*C*M/r by ring]
  exact div_le_div_of_nonneg_left (by positivity) hl (by nlinarith)

omit hk in
lemma paired (hsize : Λ^2 ≤ r) (hc : 0 ≤ C) (hm : 0 ≤ M) :
    Λ/r/C * M ≤ M/C/Λ := by
  have hl : 0 < Λ := zero_lt_one.trans_le hΛ
  have hs : 0 < r := zero_lt_one.trans_le hr
  have h₁ : Λ/r ≤ 1/Λ := by rw [div_le_div_iff₀ hs hl]; nlinarith
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ hc) hm).trans_eq (by ring)

end Band

end Kpz.ThermalRegister.Response

