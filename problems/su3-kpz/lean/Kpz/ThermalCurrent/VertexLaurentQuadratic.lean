import Kpz.ThermalCurrent.VertexLaurentCoefficient
import Kpz.ThermalVertex.Coefficients
import Kpz.ThermalCurrent.ScaledRow

/-!
# The Laurent series of one quadratic gate

Dividing by the scalar monic polynomial with the same linear
trace coefficient centers the degree-one term. The resulting scalar
geometric series has uniform coefficient bounds at a fixed ratio of
rapidity to width.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {A : Set (Mat α)} {X Y : Mat α} {n k m : ℕ} {a b : ℝ}


variable (P : ScaledRow V α s h) (u : ℝ)

def base (P : ScaledRow V α s h) (u : ℝ) :=
  ((s:ℂ)^2)⁻¹ • P.L (u*s)

def slope (P : ScaledRow V α s h) (u : ℝ) :=
  (2*(u:ℂ)) • (1:PairM α (Fin d)) + (s:ℂ)⁻¹ • P.lin

def offset (P : ScaledRow V α s h) (u : ℝ) :=
  2*(u:ℂ) + (s:ℂ)⁻¹ * P.c

def spin (P : ScaledRow V α s h) :=
  Complex.I • ((s:ℂ)⁻¹ • ∑ a, auxHom α (Fin d) (P.T a) * siteHom α (Fin d) (V.T a))

def gateSeries (P : ScaledRow V α s h) (u x : ℝ) : Series α d
  | 0 => 1
  | 1 => (x:ℂ) • spin P
  | k+2 => ((x:ℂ)^(k+2) * (-offset P u)^k) •
      (base P u - offset P u • spin P)

lemma linear_split : (s:ℂ)⁻¹ • P.lin = ((s:ℂ)⁻¹ * P.c) • 1 + spin P := by
  unfold ScaledRow.lin Mixed.leading spin
  module

lemma slope_split :
    slope P u = offset P u • 1 + spin P := by
  rw [slope,linear_split,offset,add_smul]
  abel

lemma base_split (hs : 1 ≤ s) :
    base P u = (u:ℂ)^2 • 1 + (u:ℂ) • (s:ℂ)⁻¹ • P.lin + ((s:ℂ)^2)⁻¹ • P.L 0 := by
  have hz : (s:ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hs₀ : ((s:ℂ)^2)⁻¹ * ((u:ℂ)*s)^2 = (u:ℂ)^2 := by field_simp
  have hs₁ : ((s:ℂ)^2)⁻¹ * ((u:ℂ)*s) = (u:ℂ)*(s:ℂ)⁻¹ := by field_simp
  unfold base
  rw [P.expand,Complex.ofReal_mul,Complex.ofReal_natCast]
  linear_combination (norm := module) hs₀ • (1:PairM α (Fin d)) + hs₁ • P.lin

lemma spin_trace (a : Fin N) : ntr (P.T a) = 0 := P.bracket.trace_zero a

lemma spin_center (i j : Fin d) : ntr (blkM (spin P) i j) = 0 := by
  simp only [spin,auxHom_apply,siteHom_apply,← mul_kronecker_mul,mul_one,one_mul,
    blkM_smul,blkM_sum,blkM_kron,ntr_smul,ntr_sum,
    spin_trace,mul_zero,
    sum_const_zero]

def coefficientCost (h u : ℝ) :=
  2*(1 + 2*|u| + 2*|h|)

lemma coefficientCost_pos (h u : ℝ) : 0 < coefficientCost h u := by
  unfold coefficientCost
  positivity

variable [Nonempty α] [NeZero d]

omit [Nonempty α] [NeZero d] in
lemma offset_le (hs : 1 ≤ s) :
    ‖offset P u‖ ≤ 2*|u| + h := by
  unfold offset
  refine (norm_add_le ..).trans (add_le_add ?_ (P.norm_scalar hs))
  rw [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]

lemma spin_le (hs : 1 ≤ s) : ‖spin P‖ ≤ 2*h := by
  have he : spin P = (s:ℂ)⁻¹ • P.lin - ((s:ℂ)⁻¹ * P.c) • (1:PairM α (Fin d)) := by
    rw [linear_split]
    abel
  rw [he,two_mul]
  refine (norm_sub_le ..).trans (add_le_add (P.norm_linear hs) ?_)
  rw [norm_smul,norm_one,mul_one]
  exact P.norm_scalar hs

lemma base_le (hs : 1 ≤ s) : ‖base P u‖ ≤ u^2 + |u| * h + h := by
  rw [base_split P u hs]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ?_ ?_)) (P.norm_constant hs))
  · simp only [norm_smul,norm_pow,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,
      sq_abs]
    exact le_rfl
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (P.norm_linear hs) (abs_nonneg _)

lemma gate_coeff (hs : 1 ≤ s) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ‖gateSeries P u x k‖ ≤ (coefficientCost h u * x)^k := by
  let K := coefficientCost h u / 2
  have h₁ := P.pos
  have hK : K = 1+2*|u|+2*h := by
    dsimp [K,coefficientCost]
    rw [abs_of_pos h₁]
    ring
  have ha := abs_nonneg u
  have hu : 1 ≤ K := by linarith
  have hk : coefficientCost h u = 2*K := by unfold K; ring
  have h₃ : ‖spin P‖ ≤ K := (spin_le P hs).trans (by linarith)
  have h₄ : ‖offset P u‖ ≤ K := (offset_le P u hs).trans (by linarith)
  have h₅ : ‖base P u‖ ≤ K^2 := (base_le P u hs).trans (by
    rw [hK,← sq_abs u]
    nlinarith [mul_nonneg ha h₁.le,sq_nonneg |u|,sq_nonneg h])
  rw [hk]
  match k with
  | 0 => rw [gateSeries,norm_one,pow_zero]
  | 1 =>
    rw [gateSeries,pow_one,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,
      mul_comm _ x]
    exact mul_le_mul_of_nonneg_left (h₃.trans (by linarith)) hx
  | k+2 =>
    have he : ‖base P u - offset P u • spin P‖ ≤ (2*K)^2 := by
      refine (norm_sub_le ..).trans ?_
      rw [norm_smul]
      refine (add_le_add h₅ (mul_le_mul h₄ h₃ (norm_nonneg _) (by positivity))).trans ?_
      nlinarith
    rw [gateSeries,norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hx,norm_pow,norm_neg,mul_comm (2*K),mul_pow,pow_add (2*K),
      mul_assoc]
    gcongr
    linarith

theorem gate_centered (hs : 1 ≤ s) {x : ℝ} (hx : 0 ≤ x) :
    Centered (gateSeries P u x) (coefficientCost h u) x := by
  refine ⟨rfl,fun i j => ?_,fun k i j =>
    (Kpz.ThermalVertex.norm_entry i j _).trans (gate_coeff P u hs hx k)⟩
  rw [gateSeries,blkM_smul,ntr_smul,spin_center,mul_zero]

end Laurent
end Kpz.ThermalCurrent
