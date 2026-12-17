import Kpz.ThermalVertex.Response
import Kpz.ThermalVertex.GateScalar

/-!
# From a Yangian scattering expansion to the thermal response

A single choice of constants bounds all charge transmissions and all
finite sweeps in a family of auxiliary representations. Only the
growth of the generators and their variance matter for this step.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B t u c C K : ℝ} {v : Fin N → ℝ}

variable [NeZero d]

theorem good_of_gate (V : Rep G (Fin d)) (v : Fin N → ℝ) (hv : v ≠ 0)
    (hV : 0 < V.cT) (hK : 1 ≤ K) (hc : 0 < c) (hC : 1 ≤ C) :
    ∃ B L : ℝ, 1 ≤ B ∧ 1 ≤ L ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
      (A : Rep G α) (R : Gate α d) (s : ℕ) (Λ a : ℝ),
    1 ≤ s → L ≤ Λ →
    let t := K*s
    let u := Λ*s
    (∀ b, ‖A.T b‖ ≤ t) → c*t^2 ≤ A.cT → GateAt A V u R.R →
    C⁻¹*t^2/u^2 ≤ a → a ≤ C*t^2/u^2 →
    trR (R.Rᴴ * auxHom α (Fin d) (A.act v) * R.R) = ((1-a*V.cT/A.cT:ℝ):ℂ) • A.act v →
    (∀ n : ℕ, ‖ptrA (registerSweep R (A.act v) n) -
      (a:ℂ) • sumSpin (V.act v) n - ((a/u:ℝ):ℂ) • ordered V (V.act v) n‖ ≤
      (n:ℝ)^3 * C * t^3 / u^4) →
    Good V v A R s Λ B := by
  let B := max 1 (max ((∑ b, ‖(v b:ℂ)‖) * K)
    (max ((direction V v)^2 / (2*c*(∑ b, v b ^ 2)))
    (max (C/V.cT) (max C (max (C*K^2) (C*K^3))))))
  let L := max 1 (C*V.cT/c)
  have hB : 1 ≤ B := le_max_left _ _
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨B,L,hB,hL,?_⟩
  intro α _ _ _ A R s Λ a hs hΛ t u hA hc' hR ha ha' haux he
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hΛ' := hL.trans hΛ
  have ht : 0 < t := by unfold t; positivity
  have hu : 0 < u := by unfold u; positivity
  have hL' : C*V.cT/c ≤ u^2 :=
    (le_max_right _ _).trans <| hΛ.trans <| (le_mul_of_one_le_right
      (zero_lt_one.trans_le hΛ').le hs').trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hΛ' hs') (by decide))
  refine ⟨hB,?_,vertex_loss hR hu.ne' hv ht.le hA hc hc' hB ?_,?_,?_⟩
  · refine (spin_bound v hA).trans ?_
    unfold t
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simp [B,le_max_iff]) (Nat.cast_nonneg _)
  · simp [B,le_max_iff]
  · have hrot : Rotates R A V := hR.total
    refine ⟨_,⟨rotates_act hrot v,haux⟩,?_⟩
    exact gate_singleton ht hu hV hc hC hc' (spin_variance hv hA) hL'
      (by simp [B,le_max_iff]) ha ha'
  · obtain ⟨h₁,h₂,h₃⟩ := ordered_scale (zero_lt_one.trans_le hs') (zero_lt_one.trans_le hΛ')
      hK hC (show C ≤ B by simp [B,le_max_iff]) (by simp [B,le_max_iff])
      (by simp [B,le_max_iff]) ha ha'
    refine ⟨a,a/u,C*t^3/u^4,h₁,h₂,h₃,?_⟩
    intro n
    exact (he n).trans_eq (by ring)

end Kpz.ThermalVertex
