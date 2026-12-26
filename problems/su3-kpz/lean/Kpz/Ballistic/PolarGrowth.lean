import Kpz.Ballistic.GibbsDeficit
import Kpz.ThermalCurrent.VertexGenerator

/-!
# Growth of the polarization

At infinite temperature the field has zero mean and a known second moment.
Bounding the negative part of its spectrum gives a lower bound on the
largest eigenvalue and hence, up to the Gibbs deficit, on its mean.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps
variable {C : ℝ} {P X Y : One m} {a b : ℝ}

variable {J : Type} [Fintype J]
    (R : Resolution (two (D.act p) (D.act q)) J)

variable [NeZero m]

lemma norm_act (D : Rep 𝔤 (Fin m)) (p : Fin N → ℝ) :
    ‖D.act p‖ ≤ (∑ a, |p a|) * Real.sqrt ((N:ℝ)*D.cT) := by
  rw [Rep.act,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (generator_bound D b) (abs_nonneg _)

omit [NeZero m] in
lemma tr_blocks (x : J → ℝ) (hx : ∀ j, X * R.P j = (x j:ℂ) • R.P j) :
    (trace X).re = ∑ j, x j * (R.P j).rank := by
  conv_lhs => rw [← Matrix.mul_one X,← R.total,Finset.mul_sum,trace_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hx,trace_smul,rank_trace R,smul_eq_mul,Complex.re_ofReal_mul,Complex.natCast_re]

omit [NeZero m] in
lemma value_bound (j : J) : |R.value j false| ≤ ‖D.act p‖ := by
  have h := norm_mul_le (D.act p) (R.P j)
  rw [show D.act p * R.P j = _ from R.eigen j false,norm_smul,Complex.norm_real,
    Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr (R.block j).nonzero)

lemma top_lower (i : J) (hi : ∀ j, R.value j false ≤ R.value i false)
    {L : ℝ} (hL : ‖D.act p‖ ≤ L) :
    (p ⬝ᵥ p) * D.cT ≤ R.value i false * L := by
  let r (j : J) := R.value j false
  have hz := tr_blocks (X := D.act p) R r (fun j => R.eigen j false)
  rw [D.trace_act,Complex.zero_re] at hz
  have hw : ∀ j, D.act p * D.act p * R.P j = ((r j^2:ℝ):ℂ) • R.P j := by
    intro j
    rw [Matrix.mul_assoc,show D.act p * R.P j = _ from R.eigen j false,
      Matrix.mul_smul,show D.act p * R.P j = _ from R.eigen j false,
      smul_smul,Complex.ofReal_pow,pow_two]
  have hsq := tr_blocks R _ hw
  have he := ntr_act_mul (V:=D) p p
  rw [ntr,Fintype.card_fin] at he
  replace he := congrArg ((m:ℂ) * ·) he
  simp only [mul_inv_cancel_left₀ (show (m:ℂ) ≠ 0 by exact_mod_cast NeZero.ne m)] at he
  rw [he,← Complex.ofReal_mul,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    Complex.ofReal_re] at hsq
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = _ := hsq
    _ ≤ ∑ j, ((r i - L) * (r j * (R.P j).rank) + (r i * L) * (R.P j).rank) := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc,← add_mul]
      have hn : -L ≤ r j := (abs_le.mp ((value_bound R j).trans hL)).1
      exact mul_le_mul_of_nonneg_right
        (by have he := mul_nonneg (sub_nonneg.mpr (show r j ≤ r i from hi j)) (show 0 ≤ r j + L by linarith)
            nlinarith) (by positivity)
    _ = _ := by rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← hz,ranks R,Fintype.card_fin,mul_zero,
        zero_add,mul_comm]

end Gaps

end Kpz.Ballistic
