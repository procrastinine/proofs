import Kpz.ThermalCurrent.VertexStack
import Kpz.ThermalCurrent.FamilySize

/-!
# Uniform register commutator bounds at zero rapidity

Quadratic growth of the two normalizations bounds every commutator
between rescaled auxiliary generators by a constant divided by s.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)

namespace Turn

def scale (s : ℕ) := (Real.sqrt (F.W s))⁻¹

def coefficient (s : ℕ) (a : Fin N) :=
  ((scale F s : ℂ) * Complex.I * F.κX) • (F.aux s).T a

theorem lax_linear (n : ℕ) :
    LinearGate S.V (coefficient F s) ((scale F s : ℂ) * Complex.I * F.c s)
      ((laxGate F h₁ s hs 0).Rg (r:=n)) := by
  intro i
  rw [vertex_gate,vertex_Z_loc]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add,Complex.ofReal_zero,zero_smul,
    smul_add, vertexCoupling, Finset.smul_sum, coefficient,scale,map_smul,
    smul_mul_assoc,smul_smul,Complex.ofReal_inv,mul_assoc]

theorem lax_valid (i : Fin n) :
    Valid ((laxGate F h₁ s hs 0).Rg i) := by
  refine ⟨?_,((laxGate F h₁ s hs 0).Rg_unitary i).1⟩
  rw [vertex_gate]
  simp only [Complex.ofReal_zero,zero_smul,zero_add,conjTranspose_smul,vertex_Z_herm,
    Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg]

def chargeCost (G : LieAlg N) :=
  ∑ a, ∑ b, ∑ c, |G.f a b c|

theorem chargeCost_nonneg (G : LieAlg N) : 0 ≤ chargeCost G := by
  unfold chargeCost
  positivity

theorem pairCost_le (G : LieAlg N) (a b : Fin N) :
    ∑ c, |G.f a b c| ≤ chargeCost G := by
  refine le_trans (b := ∑ b', ∑ c, |G.f a b' c|) ?_ ?_
  · exact Finset.single_le_sum (f := fun b' => ∑ c, |G.f a b' c|)
      (fun _ _ => by positivity) (Finset.mem_univ b)
  · exact Finset.single_le_sum (f := fun a' => ∑ b', ∑ c, |G.f a' b' c|)
      (fun _ _ => by positivity) (Finset.mem_univ a)

variable {F} (B : FamilySize F)

def coeffCost := F.κX^2 / B.lo * chargeCost S.𝔤 * Real.sqrt ((N:ℝ) * B.hi)

theorem coeffCost_nonneg : 0 ≤ coeffCost B := by
  have hh := B.pos
  have hc := chargeCost_nonneg S.𝔤
  unfold coeffCost
  positivity

variable {B}

theorem scale_sq (hb : B.Good s) :
    (scale F s)^2 ≤ 1 / (B.lo * (s:ℝ)^2) := by
  have hp := mul_pos B.pos (sq_pos_of_pos hb.size)
  rw [scale,inv_pow,Real.sq_sqrt (hp.le.trans hb.wl),← one_div]
  exact one_div_le_one_div_of_le hp hb.wl

theorem scale_le (hb : B.Good s) :
    scale F s ≤ (Real.sqrt B.lo)⁻¹ / (s:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,inv_pow,Real.sq_sqrt B.pos.le, ← one_div]
  exact (scale_sq hb).trans_eq (by ring)

variable [Nonempty (ι s)]

theorem comm_bound (hb : B.Good s) (a b : Fin N) :
    ‖adM ((F.aux s).T a) ((F.aux s).T b)‖ ≤
      chargeCost S.𝔤 * (Real.sqrt ((N:ℝ) * B.hi) * s) := by
  rw [ad_apply,(F.aux s).comm,norm_smul,Complex.norm_I,one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pairCost_le S.𝔤 a b) (by positivity))
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun c _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((generator_bound (F.aux s) c).trans hb.sqrt) (abs_nonneg _)

theorem coefficient_comm (hb : B.Good s) (a b : Fin N) :
    ‖adM (coefficient F s a) (coefficient F s b)‖ ≤ coeffCost B / (s:ℝ) := by
  have hu : 0 ≤ scale F s := by unfold scale; positivity
  have hp := hb.size
  have hl := B.pos
  rw [coefficient,coefficient,ad_apply,smul_mul_smul_comm,smul_mul_smul_comm,
    ← smul_sub,norm_smul,← sq,norm_pow,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_of_nonneg hu,Complex.norm_real, Real.norm_eq_abs,mul_pow,sq_abs]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (scale_sq hb) (sq_nonneg _)) (comm_bound hb a b)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold coeffCost
  field_simp

end Turn
end Kpz.ThermalCurrent
