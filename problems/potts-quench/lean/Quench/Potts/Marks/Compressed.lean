module

public import Quench.Potts.Marks.Times

/-!
# A matrix estimate from a two-point bound on a single rectangle

For a fixed pair of energy ceilings one rectangle suffices. Its time
period is chosen in terms of the incoming temperature parameter and
both cutoffs. The bound for one momentum difference saves one power
of the outgoing energy.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n N : ℕ} {l u v H K δ r A B : ℝ} {P : Bulk l}

def MatrixBound (S : RowSpectrum C n) [NeZero n] (f : C → ℝ) (l K H u A : ℝ) : Prop :=
  S.column f l K H ≤ A * (1+min H n)^u ∧
    ∀ ω : ℂ, S.channel f l K H ω ≤ A * (1+min H n)^(u-1)

def modeCost (u r : ℝ) :=
  (1 + powerSumCost u / r) * (1+(slope*r)⁻¹)^2

theorem modeCost_pos (hu : 1 < u) (hr : 0 < r) : 0 < modeCost u r := by
  have := slope_pos
  have := powerSumCost_pos hu
  unfold modeCost
  positivity

theorem inverse_size (hd : 0 < δ) (hd' : δ ≤ 1) (hr : 0 < r)
    (hN : 0 < N) (hl : r*N ≤ n) (hH : 1 ≤ H) (hv : 0 ≤ v) (hv' : v ≤ 2) :
    ((N:ℝ)/(interior δ H n + 1:ℕ))^v ≤
      ((1+(slope*r)⁻¹)^2 * exp (2/δ)) * (1+min H n)^v := by
  have hp := slope_pos
  have h₁ : (δ*slope*r)⁻¹ ≤ (1+(slope*r)⁻¹) * exp (1/δ) := by
    rw [mul_assoc,mul_inv,mul_comm]
    refine mul_le_mul (le_add_of_nonneg_left zero_le_one) ?_ (by positivity) (by positivity)
    rw [← one_div]
    linarith [add_one_le_exp (1/δ)]
  have h₂ : 1 ≤ (1+(slope*r)⁻¹) * exp (1/δ) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (one_le_exp_iff.mpr (by positivity))
  have hmin : 0 ≤ (1:ℝ)+min H n := by have := zero_le_one.trans hH;positivity
  refine (rpow_le_rpow (by positivity) (interior_separation hd hd' hr hN hl hH) hv).trans ?_
  rw [Real.mul_rpow (by positivity) hmin]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hmin _)
  refine (rpow_le_rpow (by positivity) h₁ hv).trans
    ((rpow_le_rpow_of_exponent_le h₂ hv').trans_eq ?_)
  rw [rpow_two,mul_pow,← Real.exp_nat_mul]
  rw [Nat.cast_ofNat, ← mul_div_assoc, mul_one]

variable [NeZero n] {S : RowSpectrum C n} {f : C → ℝ}

theorem MatrixBound.mono (h : S.MatrixBound f l K H u A) (hH : 1 ≤ H) (hAB : A ≤ B) :
    S.MatrixBound f l K H u B := by
  have hmin : 0 ≤ (1:ℝ)+min H n := by have := zero_le_one.trans hH;positivity
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hAB (rpow_nonneg hmin _)),
    fun ω => (h.2 ω).trans (mul_le_mul_of_nonneg_right hAB (rpow_nonneg hmin _))⟩

theorem MatrixBound.of_column (h : S.column f l K H ≤ A)
    (hH : 1 ≤ H) (hu : 1 < u) (hA : 0 ≤ A) :
    S.MatrixBound f l K H u A := by
  have hmin : (1:ℝ) ≤ 1+min H n := le_add_of_nonneg_right
    (le_min (zero_le_one.trans hH) (Nat.cast_nonneg _))
  exact ⟨h.trans (le_mul_of_one_le_right hA (Real.one_le_rpow hmin (by linarith))),
    fun ω => (S.channel_le _ _ _ _ ω).trans (h.trans (le_mul_of_one_le_right hA
      (Real.one_le_rpow hmin (sub_nonneg.mpr hu.le))))⟩

variable (D : Calibrated C P) (h : S.Orthonormal)
include h D

theorem Orthonormal.compressed
    (hd : 0 < δ) (hd' : δ ≤ 1) (hr : 0 < r) (hN : 0 < N) (hl : r*N ≤ n)
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hk : K ≤ slope*n)
    (hu : 1 < u) (hu' : u ≤ 2) (hA : 0 ≤ A)
    (hp : SpinTorus.axis P f n (interior δ H n) (exterior δ n) ≤
        A * ((N:ℝ)/(interior δ H n+1:ℕ))^u ∧
      ∀ ω, S.mode P f (interior δ H n) (exterior δ n) ω ≤
        A * (powerSumCost u * ((N:ℝ)/n)) * ((N:ℝ)/(interior δ H n+1:ℕ))^(u-1)) :
    S.MatrixBound f l K H u (modeCost u r * exp (δ*K+1+2/δ) * A) := by
  have he := fun i hi j hj => S.time_weights D hd hd' hK hk hH (i := i) (j := j) hi hj
  have hcost := powerSumCost_pos hu
  have h₁ : 1 ≤ 1+powerSumCost u / r := le_add_of_nonneg_right (by positivity)
  have h₂ : powerSumCost u * ((N:ℝ)/n) ≤ 1+powerSumCost u / r := by
    have hn := NeZero.pos n
    rw [← mul_div_assoc]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [div_le_div_iff₀ (by positivity) hr,mul_assoc,mul_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_left hl hcost.le
  have compare (v M : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 2)
      (hm : 0 ≤ M) (hm' : M ≤ 1+powerSumCost u / r) :
      exp (δ*K+1) * (A * M * ((N:ℝ)/(interior δ H n+1:ℕ))^v) ≤
        modeCost u r * exp (δ*K+1+2/δ) * A * (1+min H n)^v := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hm' hA)
        (inverse_size hd hd' hr hN hl hH hv hv') (by positivity) (by positivity))
      (exp_pos _).le).trans_eq ?_
    rw [modeCost,exp_add (δ*K+1)]
    ring
  constructor
  · refine (h.column_weight D f he).trans ((mul_le_mul_of_nonneg_left hp.1
      (exp_pos _).le).trans ?_)
    simpa only [mul_one] using compare u 1 (by linarith) hu' zero_le_one h₁
  intro ω
  exact (S.channel_weight f he ω).trans ((mul_le_mul_of_nonneg_left (hp.2 ω)
    (exp_pos _).le).trans (compare _ _ (by linarith) (by linarith) (by positivity) h₂))

end Quench.Potts.RowSpectrum
