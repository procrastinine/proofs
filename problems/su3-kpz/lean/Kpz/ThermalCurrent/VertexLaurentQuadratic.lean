import Kpz.ThermalCurrent.VertexLaurentCoefficient
import Kpz.ThermalVertex.Coefficients
import Kpz.ThermalCurrent.VertexQuadraticGapForm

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


open Quadratic Kpz.ThermalRegister.Casimir

variable (P : Quadratic V α s h) (u : ℝ)

def base (P : Quadratic V α s h) (u : ℝ) :=
  ((s:ℂ)^2)⁻¹ • P.L (u*s)

def slope (P : Quadratic V α s h) (u : ℝ) :=
  (2*(u:ℂ)) • (1:PairM α (Fin d)) + Complex.I • P.scaled false

def offset (s : ℕ) (h u : ℝ) :=
  2*(u:ℂ) + Complex.I * ((s:ℂ)⁻¹ * ((h:ℂ)/2))

def spin (P : Quadratic V α s h) :=
  Complex.I • ((s:ℂ)⁻¹ • P.X)

def gateSeries (P : Quadratic V α s h) (u x : ℝ) : Series α d
  | 0 => 1
  | 1 => (x:ℂ) • spin P
  | k+2 => ((x:ℂ)^(k+2) * (-offset s h u)^k) •
      (base P u - offset s h u • spin P)

lemma slope_split :
    slope P u = offset s h u • 1 + spin P := by
  change (2*(u:ℂ)) • (1:PairM α (Fin d)) +
    Complex.I • ((s:ℂ)⁻¹ • (P.X + ((h:ℂ)/2) • 1)) = _
  rw [offset,spin,add_smul,smul_add]
  module

lemma base_split (hs : 1 ≤ s) :
    base P u = (u:ℂ)^2 • 1 + P.even +
      Complex.I • ((u:ℂ) • P.scaled false - P.scaled true) := by
  have hz : (s:ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hs₀ : ((s:ℂ)^2)⁻¹ * ((u:ℂ)*s)^2 = (u:ℂ)^2 := by field_simp
  have hs₁ : ((s:ℂ)^2)⁻¹ * ((u:ℂ)*s) = (u:ℂ)*(s:ℂ)⁻¹ := by field_simp
  unfold base L even scaled C
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,add_smul,smul_add,smul_sub,
    smul_add,smul_smul,hs₀,smul_comm _ Complex.I,smul_sub,smul_smul _ _ P.W,hs₁]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  module

lemma spin_trace (a : Fin N) : ntr (P.T a) = 0 := by
    have ht := congrArg ntr (Quadratic.Vector.eigen (P:=P) P.bracket a)
    have hz (X Y : Mat α) : ntr (adM X Y) = 0 := by
      rw [ad_apply,ntr_sub,ntr_mul_comm,sub_self]
    simp only [laplace,ntr_sum,hz,sum_const_zero,ntr_smul] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_left (Complex.ofReal_ne_zero.mpr G.Cadj_pos.ne')

lemma spin_center (i j : Fin d) : ntr (blkM (spin P) i j) = 0 := by
  simp only [spin,Quadratic.X,Quadratic.coupling,blkM_smul,blkM_sum,blkM_kron,ntr_smul,ntr_sum,
    spin_trace,mul_zero,
    sum_const_zero]

def coefficientCost (h u : ℝ) :=
  2*(1 + 2*|u| + |h|/2 + size h)

lemma coefficientCost_pos (h u : ℝ) : 0 < coefficientCost h u := by
  unfold coefficientCost size
  positivity

variable [Nonempty α] [NeZero d]

omit [Nonempty α] [NeZero d] in
lemma offset_le (s : ℕ) (hs : 1 ≤ s) (h u : ℝ) :
    ‖offset s h u‖ ≤ 2*|u| + |h|/2 := by
  unfold offset
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul,norm_inv,norm_div,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,Complex.norm_natCast,one_mul]
  norm_num
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h₁)

lemma spin_le (hs : 1 ≤ s) : ‖spin P‖ ≤ size h + |h|/2 := by
  have he : spin P = Complex.I • P.scaled false -
      (Complex.I * ((s:ℂ)⁻¹ * ((h:ℂ)/2))) • (1:PairM α (Fin d)) := by
    change _ = Complex.I • ((s:ℂ)⁻¹ • (P.X + ((h:ℂ)/2) • 1)) - _
    unfold spin
    module
  rw [he]
  refine (norm_sub_le ..).trans ?_
  simp only [norm_smul,norm_mul,norm_inv,norm_div,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,Complex.norm_natCast,norm_one,one_mul,mul_one]
  refine add_le_add (P.norm_scaled hs _) ?_
  norm_num
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h₁)


lemma base_le (hs : 1 ≤ s) : ‖base P u‖ ≤ u^2 + size h + (|u| * size h + size h) := by
  rw [base_split P u hs]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans ?_) ?_)
  · simp only [norm_smul,norm_pow,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,
      sq_abs]
    exact add_le_add le_rfl (P.norm_even hs)
  rw [norm_smul,Complex.norm_I,one_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ (P.norm_scaled hs _))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (P.norm_scaled hs _) (abs_nonneg _)

lemma gate_coeff (hs : 1 ≤ s) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ‖gateSeries P u x k‖ ≤ (coefficientCost h u * x)^k := by
  let K := coefficientCost h u / 2
  have h₁ := P.pos
  have h₂ := size_pos h₁
  have hu : 1 ≤ K := by
    dsimp [K,coefficientCost]
    nlinarith [abs_nonneg u,abs_nonneg h,mul_nonneg (abs_nonneg u) h₂.le]
  have hk : coefficientCost h u = 2*K := by unfold K; ring
  have h₃ : ‖spin P‖ ≤ K := (spin_le P hs).trans (by
    dsimp [K,coefficientCost]
    nlinarith [abs_nonneg u,mul_nonneg (abs_nonneg u) h₂.le])
  have h₄ : ‖offset s h u‖ ≤ K := (offset_le s hs h u).trans (by
    dsimp [K,coefficientCost]
    nlinarith [mul_nonneg (abs_nonneg u) h₂.le])
  have h₅ : ‖base P u‖ ≤ K^2 := (base_le P u hs).trans (by
    have hK : 1+2*|u|+size h ≤ K := by unfold K coefficientCost; linarith [abs_nonneg h]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hK 2)
    nlinarith [sq_abs u,abs_nonneg u,mul_nonneg (abs_nonneg u) h₂.le])
  rw [hk]
  match k with
  | 0 => rw [gateSeries,norm_one,pow_zero]
  | 1 =>
    rw [gateSeries,pow_one,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,
      mul_comm _ x]
    exact mul_le_mul_of_nonneg_left (h₃.trans (by linarith)) hx
  | k+2 =>
    have he : ‖base P u - offset s h u • spin P‖ ≤ (2*K)^2 := by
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
