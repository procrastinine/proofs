import Kpz.ThermalCurrent.VertexQuadraticExchange
import Kpz.ThermalTransport.Auxiliary
import Kpz.Profile.ScatterGapForms
import Kpz.ThermalRegister.SpinResidualBound

/-!
# Uniform bounds for the quadratic coefficients

Subtracting the two unnormalized gates at opposite rapidities isolates
W. The optimal rapidity makes r(u)/u equal the top eigenvalue bound,
so one does not need the dimension or multiplicity of any summand.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir
open Kpz.ThermalTransport.Auxiliary Kpz.Profile.Scatter.Gap

variable [Nonempty α] [NeZero d]

lemma width_pos (s : ℕ) (hh : 0 < h) : 0 < width s h := by
  unfold width
  positivity

lemma width_sub_pos (s : ℕ) (hh : 0 < h) : 0 < (width s h)^2 - (h/6)^2 := by
  unfold width
  nlinarith [Nat.cast_nonneg (α:=ℝ) s]

theorem norm_L (u : ℝ) : ‖P.L u‖ = r s h u := by
  have hr := r_pos s P.pos u
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (P.L u)
  rw [P.L_left,norm_smul,norm_one,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr] at hn
  nlinarith [norm_nonneg (P.L u)]

omit [Nonempty α] [NeZero d] in
lemma odd_L (u : ℝ) : P.L u - P.L (-u) = (2*(u:ℂ)*Complex.I) • P.W := by
  simp only [L,Complex.ofReal_neg,neg_sq]
  module

theorem norm_W : ‖P.W‖ ≤ width s h := by
  let u := Real.sqrt ((width s h)^2 - (h/6)^2) / 2
  have hu : 0 < u := half_pos (Real.sqrt_pos.2 (width_sub_pos s P.pos))
  have hu' : u^2 = ((width s h)^2 - (h/6)^2) / 4 := by
    rw [show u = _ from rfl,div_pow,Real.sq_sqrt (width_sub_pos s P.pos).le]
    norm_num
  have hr (x : ℝ) (hx : x^2 = u^2) : r s h x = u * width s h := by
    have hq : (r s h x)^2 = (u * width s h)^2 := by
      rw [r_sq,show x^4 = (x^2)^2 from by ring,hx,mul_pow,hu',c]
      ring
    nlinarith [r_pos s P.pos x,mul_pos hu (width_pos s P.pos)]
  have hm := norm_sub_le (P.L u) (P.L (-u))
  rw [P.odd_L,P.norm_L,P.norm_L,hr _ rfl,hr _ (neg_sq u),norm_smul,norm_mul,
    Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,
    show ‖(2:ℂ)‖ = 2 from by norm_num] at hm
  exact le_of_mul_le_mul_left (hm.trans_eq (by ring)) (show 0 < 2*u by positivity)

lemma r_zero (hh : 0 < h) : r s h 0 = ((width s h)^2 - (h/6)^2) / 4 := by
  have hr := r_sq s h 0
  norm_num at hr
  nlinarith [r_pos s hh 0,width_sub_pos s hh]

lemma real_imag : ‖P.C‖ ≤ r s h 0 ∧ ‖P.Y‖ ≤ r s h 0 := by
  have he : P.L 0 = P.C - Complex.I • P.Y := by
    simp [L,C,sub_eq_add_neg]
  have hh : (P.L 0)ᴴ = P.C + Complex.I • P.Y := by
    rw [he]
    simp [P.hermC,P.hermY]
  constructor
  · have hb := norm_add_le (P.L 0) (P.L 0)ᴴ
    rw [Matrix.l2_opNorm_conjTranspose,P.norm_L,
      show P.L 0 + (P.L 0)ᴴ = (2:ℂ) • P.C from by rw [hh,he]; module,
      norm_smul,show ‖(2:ℂ)‖ = 2 from by norm_num] at hb
    linarith
  have hb := norm_sub_le (P.L 0)ᴴ (P.L 0)
  rw [Matrix.l2_opNorm_conjTranspose,P.norm_L,
    show (P.L 0)ᴴ - P.L 0 = (2*Complex.I) • P.Y from by rw [hh,he]; module,
    norm_smul,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖ = 2 from by norm_num] at hb
  linarith

theorem norm_C : ‖P.C‖ ≤ (width s h)^2/4 :=
  P.real_imag.1.trans (by rw [r_zero (s:=s) P.pos]; linarith [sq_nonneg (h/6)])

theorem norm_Y : ‖P.Y‖ ≤ (width s h)^2/4 :=
  P.real_imag.2.trans (by rw [r_zero (s:=s) P.pos]; linarith [sq_nonneg (h/6)])

omit [Nonempty α] [NeZero d] in
lemma D_site (a : Fin N) : P.D a = adM (siteR V a) P.W := by
  have he := (P.W_total a).eq
  simp only [D,ad_apply,Matrix.mul_add,Matrix.add_mul] at he ⊢
  linear_combination (norm := module) he

theorem norm_D (a : Fin N) : ‖P.D a‖ ≤ 2*‖V.T a‖ * width s h := by
  have hv : ‖siteR (ι:=α) V a‖ ≤ ‖V.T a‖ := norm_siteHom _ _
  rw [P.D_site,ad_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [mul_comm ‖P.W‖,← two_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hv P.norm_W (norm_nonneg _) (norm_nonneg _))
    (by norm_num)

end Quadratic
end Kpz.ThermalCurrent
