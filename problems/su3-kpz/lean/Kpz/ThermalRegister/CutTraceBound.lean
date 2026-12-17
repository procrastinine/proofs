import Kpz.ThermalRegister.CutBoxNorm

/-!
# Partial traces of thermal pairs

Taking a partial trace before estimating local expectations keeps the
constant independent of the size of a register. In the block expansion
of the trace, Cauchy–Schwarz pairs the two normalized block sums exactly.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [Nonempty α] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (H : Matrix ι ι ℂ) (β : ℝ) (X Y : Matrix (α × ι) (α × ι) ℂ)

lemma thermalNorm_blocks (hh : Hᴴ = H) :
    thermalNorm (siteHom α _ H) β X ^ 2 = (Fintype.card α:ℝ)⁻¹ *
      ∑ a, ∑ b, thermalNorm H β (block b a X) ^ 2 := by
  have hj : (siteHom α _ H)ᴴ = siteHom α _ H := by rw [conjTranspose_siteHom,hh]
  rw [thermalNorm_sq _ _ _ hj,square_blocks]
  simp only [thermalNorm_sq _ _ _ hh]

lemma trace_pair (hh : Hᴴ = H) :
    ‖ptrA (Xᴴ * Y)‖ ≤ (Fintype.card ι * Real.exp (|β| * ‖H‖)) ^ 2 *
      thermalNorm (siteHom α _ H) β X * thermalNorm (siteHom α _ H) β Y := by
  let u (a : α × α) := thermalNorm H β (block a.2 a.1 X)
  let v (a : α × α) := thermalNorm H β (block a.2 a.1 Y)
  let c := Fintype.card ι * Real.exp (|β| * ‖H‖)
  let w := (Fintype.card α:ℝ)⁻¹
  have hw : 0 ≤ w := by unfold w; positivity
  have hs : w * ∑ a, ∑ b, u (a,b) * v (a,b) ≤
      thermalNorm (siteHom α _ H) β X * thermalNorm (siteHom α _ H) β Y := by
    refine (sq_le_sq₀ (mul_nonneg hw (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (thermalNorm_nonneg _ _ _) (thermalNorm_nonneg _ _ _)))
      (mul_nonneg (thermalNorm_nonneg _ _ _) (thermalNorm_nonneg _ _ _))).mp ?_
    have he := sum_mul_sq_le_sq_mul_sq univ u v
    simp only [Fintype.sum_prod_type] at he
    rw [mul_pow,mul_pow,thermalNorm_blocks _ _ _ hh,thermalNorm_blocks _ _ _ hh,
      mul_mul_mul_comm (Fintype.card α:ℝ)⁻¹,← sq]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  rw [ptrA_blocks,norm_smul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ w * ∑ a, ∑ b, c^2 * (u (a,b) * v (a,b)) := by
      refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun a _ => ?_) hw
      rw [block_mul]
      refine norm_sum_le_of_le _ fun b _ => ?_
      rw [block_star]
      refine (norm_mul_le _ _).trans ?_
      rw [show ‖(block b a X)ᴴ‖ = ‖block b a X‖ from norm_star _]
      exact (mul_le_mul (thermal_peak H β _ hh) (thermal_peak H β _ hh)
        (norm_nonneg _) (mul_nonneg (by positivity) (thermalNorm_nonneg _ _ _))).trans
        (le_of_eq (by unfold u v c; ring))
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      rw [mul_left_comm w, mul_assoc ((Fintype.card ι * Real.exp (|β| * ‖H‖) : ℝ)^2)]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

variable [NeZero d] (η : Bond d)

def traceGrowth := ((d:ℝ)^5 * Real.exp (4 * (|β| * ‖η.h‖))) ^ 2

lemma traceGrowth_pos : 0 < traceGrowth β η := by
  have : 0 < d := NeZero.pos _
  unfold traceGrowth
  positivity

lemma trace_window (hl : 1 ≤ l) (U V : Joint α d (edges l+1)) :
    ‖ptrA (Uᴴ * V)‖ ≤ (traceGrowth β η)^l * thermal η β U * thermal η β V := by
  have he : ‖η.HZ 0 (edges l+1)‖ ≤ edges l * ‖η.h‖ := by
    rw [HZ_bonds]
    refine (norm_sum_le_of_le _ (fun _ _ => norm_bond η 0 _ _)).trans ?_
    simp
  refine (trace_pair _ β U V (η.HZ_conjTranspose 0 _)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (thermal_nonneg _ _ _))
      (thermal_nonneg _ _ _))
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.one_le
  rw [card_Cfg]
  conv_rhs => rw [traceGrowth,← pow_mul,mul_comm 2 l,pow_mul,mul_pow,← pow_mul,← Real.exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul
    (pow_le_pow_right₀ hd (show edges l+1 ≤ 5*l by unfold edges; omega)) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (by positivity)) 2
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  have h : (edges l:ℝ) ≤ 4 * l := by exact_mod_cast (show edges l ≤ 4*l by unfold edges; omega)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (abs_nonneg _)).trans (le_of_eq (by ring))

end Auxiliary
end Kpz.ThermalTransport
