import Kpz.ThermalVertex.Single
import Kpz.ThermalVertex.Sweep
import Kpz.ThermalCurrent.SpinTransfer

/-!
# Leading terms of the current through a block

For a rational gate at nonzero rapidity, the leading coefficient
of the ordered pair is the single-site loss divided by the rapidity.
The error is cubic in the number of sites, uniformly in the register.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}


variable [Nonempty α] {a : ℝ}

theorem Mode.transfer (h : Mode V R a) (hr : Rotates R A V) :
    SpinTransfer A V R (a:ℂ) := by
  intro v
  change trL (R.Rᴴ * auxHom α (Fin d) (A.act v) * R.R - auxHom α _ (A.act v)) = _
  have hs (b) : trLL (R.Rᴴ * auxHom α (Fin d) (A.T b) * R.R - auxHom α _ (A.T b)) =
      (a:ℂ) • V.T b := h.from_aux hr b
  change trLL _ = _
  simp only [Rep.act,map_sum,map_smul,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,← Finset.sum_sub_distrib,← smul_sub,hs,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [Nonempty α] in
theorem linear_coupling (A : Rep G α) (V : Rep G (Fin d)) (u : ℝ)
    (v : Fin N → ℝ) {n : ℕ} (j : Fin n) :
    linear A V u v j = (Complex.I * (u:ℂ)⁻¹) • adM (auxHom α _ (A.act v))
      (vertexCoupling A (fun k => loc j (V.T k))) := by
  rw [linear_apply,div_eq_mul_inv,pairX,map_sum,vertexCoupling]
  simp_rw [thA_kron]

open OrderedSweep

theorem Mode.expansion (h : Mode V R a) (hr : Rotates R A V)
    (u : ℝ) (v : Fin N → ℝ) (n : ℕ) :
    ptrA (mixedError R (auxHom α _ (A.act v)) (linear A V u v) (univ : Finset (Fin n))) =
      ptrA (registerSweep R (A.act v) n) - (a:ℂ) • Block.sumSpin (V.act v) n -
        ((a/u:ℝ):ℂ) • ordered V (V.act v) n := by
  have ht : ptrA (auxHom α (Cfg d n) (A.act v)) = 0 := by
    change trL (A.act v ⊗ₖ (1 : Obs d n)) = 0
    rw [trL_kron, A.ntr_act, zero_smul]
  have hb := h.transfer hr
  rw [mixedError,full,pairs_full,← ptrAL_apply,map_sub,map_sub,map_sub,
    ptrAL_apply,ptrAL_apply,ptrAL_apply,ptrAL_apply,ht,sub_zero,
    hb.pair_sum (linear_coupling A V u v),hb.spin_sum,Complex.ofReal_div,div_eq_mul_inv]

theorem sweep_bound [NeZero d] (V : Rep G (Fin d)) (v : Fin N → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
      (A : Rep G α) (R : Gate α d) (t u a : ℝ),
      0 ≤ t → (∀ b, ‖A.T b‖ ≤ t) → u ≠ 0 → GateAt A V u R.R → Mode V R a → C*t ≤ |u| →
      ∀ n : ℕ, ‖ptrA (registerSweep R (A.act v) n) - (a:ℂ) • Block.sumSpin (V.act v) n -
        ((a/u:ℝ):ℂ) • ordered V (V.act v) n‖ ≤ (n:ℝ)^3 * C * t^3 / u^4 := by
  obtain ⟨C,hC,he⟩ := traced_bound V v
  refine ⟨C,hC,?_⟩
  intro α _ _ _ A R t u a ht hA hu hR h hL n
  have H := he α A R t u ht hA hu hR hL (univ : Finset (Fin n))
  rw [h.expansion (defect_total hR),card_univ,Fintype.card_fin] at H
  exact H

end Kpz.ThermalVertex
