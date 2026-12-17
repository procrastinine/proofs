import Kpz.ThermalCurrent.VertexLaurentSchedule

/-!
# Integer powers for the scales

Take a width ratio r^(a+2), averaging r^(2a+1) copies at each
level. The first r lags permit a loss of one further factor of r in
the variance. All other lags can be bounded to arbitrary order.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]


namespace Powers

def copies (a r : ℕ) := r^(2*a+1)
def spacing (a r : ℕ) := r^(a+2)
def precision (a M : ℕ) := 2*a*M+1

variable {r a M j : ℕ} {q : ℝ}

lemma spacing_gt (a : ℕ) (hr : 1 < r) : 1 < spacing a r :=
  one_lt_pow₀ hr (by omega)

lemma copies_pos (a : ℕ) (hr : 1 < r) : 0 < copies a r :=
  pow_pos (by omega) _

lemma mass_budget (a : ℕ) (hr : 1 < r) (hj : j ≤ r) :
    (j:ℝ) * copies a r / (spacing a r : ℝ)^2 ≤ ((r:ℝ)⁻¹)^2 := by
  have hn : 0 < (r:ℝ) := by positivity
  rw [copies,spacing,Nat.cast_pow,Nat.cast_pow,←pow_mul,inv_pow,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc,←pow_add,
    show (a+2)*2 = 1+(2*a+1+2) by omega, pow_add _ 1,pow_one]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)

lemma short_lag (a : ℕ) (hr : 1 < r) :
    (((2*r+1:ℕ):ℝ) / copies a r)*(r:ℝ)^(2*a) ≤ 3 := by
  have hn : 0 < (r:ℝ) := by positivity
  have ht : 1 < (r:ℝ) := by exact_mod_cast hr
  rw [copies,Nat.cast_pow,pow_succ]
  push_cast
  field_simp
  linarith

lemma long_lag (h : (r:ℝ)^precision a M * q^r ≤ 1) (hq : 0 ≤ q)
    (hr : 1 < r) (hj : j ≤ M) :
    (q^r + ((r:ℝ)⁻¹)^precision a M) * (r:ℝ)^(2*a*j) ≤ 2 := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr.le
  have hn : 0 < (r:ℝ) := by positivity
  have hl : 2*a*j ≤ precision a M := (Nat.mul_le_mul_left _ hj).trans (Nat.le_succ _)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr' hl)
    (add_nonneg (pow_nonneg hq r) (by positivity : 0 ≤ ((r:ℝ)⁻¹)^precision a M))).trans
  rw [add_mul,inv_pow,inv_mul_cancel₀ (by positivity),mul_comm]
  linarith

lemma step {x y C D : ℝ} (hr : 1 < r) (hx : 0 ≤ x) (hC : 0 ≤ C) (hD : 2*C ≤ D)
    (h : (r:ℝ)^precision a M * q^r ≤ 1) (hq : 0 ≤ q) (hj : j+1 ≤ M)
    (hx' : x * (r:ℝ)^(2*a*j) ≤ D*4^j)
    (hy : y ≤ (((2*r+1:ℕ):ℝ) / copies a r)*x +
      C * (q^r + ((r:ℝ)⁻¹)^precision a M)) :
    y * (r:ℝ)^(2*a*(j+1)) ≤ D*4^(j+1) := by
  have h₁ : (((2*r+1:ℕ):ℝ) / copies a r)*x*(r:ℝ)^(2*a*(j+1)) ≤ 3*(D*4^j) := by
    rw [mul_add (2*a),mul_one,pow_add]
    have he := mul_le_mul (short_lag a hr) hx' (by positivity) (by norm_num)
    convert he using 1
    ring
  have h₂ := mul_le_mul_of_nonneg_left (long_lag h hq hr hj) hC
  have h₃ : D ≤ D*4^j := le_mul_of_one_le_right (by linarith)
    (one_le_pow₀ (by norm_num))
  apply (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ (r:ℝ)^(2*a*(j+1)))).trans
  rw [add_mul,mul_assoc C,pow_succ (4:ℝ)]
  linarith

end Powers
end Laurent
end Kpz.ThermalCurrent
