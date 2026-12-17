import Kpz.ThermalCurrent.FamilyGap

/-!
# Thermal spin loss on arbitrary intervals

The factor from the size of the register spin cancels the growth
of the squared gate normalization. The estimate is uniform in the
rapidity and applies also to the last, partly visited block.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalState.Block Kpz.ThermalTransport ScalarBlock


variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)


namespace FamilySize

variable {F} {H : FamilySize F} {Λ : ℝ}


def lossCost (H : FamilySize F) (v : Fin N → ℝ) : ℝ :=
  (2 * H.hi * ‖S.V.act v‖^2) / (H.lo * ∑ b, v b ^ 2)

theorem lossCost_nonneg (H : FamilySize F) (v : Fin N → ℝ) :
    0 ≤ H.lossCost v := by
  have hl := H.pos
  have hu := H.hi_pos
  unfold lossCost
  positivity

theorem Good.comparison (h : H.Good s) :
    F.W s * H.lo ≤ H.hi * (F.aux s).cT :=
  (mul_le_mul_of_nonneg_right h.wu H.pos.le).trans ((by ring :
    H.hi * (s:ℝ)^2 * H.lo = H.hi * (H.lo * (s:ℝ)^2)).le.trans
      (mul_le_mul_of_nonneg_left h.vl H.hi_pos.le))

variable [NeZero d] [Nonempty (ι s)]

theorem cost_bound (v : Fin N → ℝ) :
    u^2 * vertexCost (laxGate F h₁ s hs u) ((F.aux s).act v) ^ 2 ≤
      4 * F.W s * ‖S.V.act v‖^2 := by
  have hd := lax_W_pos F h₁ hs u
  have hw := (h₁ s hs).1
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (lax_vertex_cost F h₁ hs u v) 2) (sq_nonneg u)).trans ?_
  rw [mul_pow,scatteringSize,div_pow,mul_pow,Real.sq_sqrt hw.le,Real.sq_sqrt hd.le,
    div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hd]
  nlinarith only [show 0 ≤ (F.W s)^2*‖S.V.act v‖^2 by positivity]

theorem Good.loss (h : H.Good s) {v : Fin N → ℝ} (hv : v ≠ 0) {x l : ℝ}
    {h₁ : F.R1} {hs : 1 ≤ s}
    (he : 2 * SpinInput.variance (F.aux s) v * x ≤
       (l * vertexCost (laxGate F h₁ s hs u) ((F.aux s).act v))^2) :
    u^2 * x ≤ H.lossCost v * l^2 := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hv
  have hq : 0 < ∑ b, v b ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨b,Finset.mem_univ b,sq_pos_of_ne_zero hb⟩
  have ha := h.variance
  have hl := H.pos
  have hc := mul_le_mul_of_nonneg_left (cost_bound (F := F) h₁ hs u v) (sq_nonneg l)
  have hh := mul_le_mul_of_nonneg_left he (sq_nonneg u)
  rw [mul_pow,SpinInput.variance] at hh
  rw [lossCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(F.aux s).cT by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hc hl.le,
    mul_le_mul_of_nonneg_left hh hl.le,
    mul_le_mul_of_nonneg_right h.comparison (show 0 ≤ l^2*‖S.V.act v‖^2 by positivity)]

end FamilySize
end Kpz.ThermalCurrent
