import Kpz.ThermalOrder.FieldVariation

/-!
# A summable bound for the response of one site

The response to a uniform field is a sum over displacements from the
middle site. Exponential clustering bounds this sum uniformly on a
compact interval of inverse temperatures and for all conserved fields.
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two Invariant Test)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalOrder

variable {d n : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ p q : One d}

namespace Boundary

open Kpz.Experiment

def pair (η : Bond d) (β : ℝ) (ψ q p : One d) (n : ℕ) (x : ℤ) : ℝ :=
  (connected (fieldEnergy η β ψ (edges n)) 1 (loc (middle n).castSucc q)
    (spinAt p (edges n) (n+1+x))).re

theorem pair_sum (η : Bond d) (β : ℝ) (ψ q p : One d) (n : ℕ) :
    ∑' x : ℤ, pair η β ψ q p n x =
      (connected (fieldEnergy η β ψ (edges n)) 1 (loc (middle n).castSucc q)
        (∑ i : Fin (edges n+1), loc i p)).re := by
  let K := fieldEnergy η β ψ (edges n)
  let A := loc (middle n).castSucc q
  let f := fun y : ℤ => (connected K 1 A (spinAt p (edges n) y)).re
  change ∑' x : ℤ, f (Equiv.addLeft (n+1 : ℤ) x) = (connected K 1 A (sumSpin p (edges n+1))).re
  rw [Equiv.tsum_eq,tsum_eq_sum (s:=box (edges n)),← spinAt_total,
    connected_sum_right,Complex.re_sum]
  · intro x hx
    simp only [box,mem_Icc] at hx
    simp [f,spinAt_outside p (n:=edges n) (x:=x) (by omega),connected,gibbs_zero_matrix]

theorem pair_bound (η : Bond d) (β : ℝ) (q p : One d) :
    ∃ b : ℤ → ℝ, Summable b ∧ ∀ {ψ : One d}, Admissible η ψ → ∀ s : ℝ, |s| ≤ |β| →
      ∀ (n : ℕ) (x : ℤ), ‖pair η s ψ q p n x‖ ≤ b x := by
  obtain ⟨C,κ,hC,hκ,hd⟩ := decorrelation_all η β
  have hc : 0 ≤ C := by linarith
  refine ⟨fun x => ((C+2)*‖q‖*‖p‖)*Real.exp (-(κ*|(x:ℝ)|)),
    (summable_exp hκ).mul_left _,fun {ψ} hψ s hs n x => ?_⟩
  let i := (middle n).castSucc
  let K := fieldEnergy η s ψ (edges n)
  have he : Decorrelated K 1 C κ := hd hψ s hs (edges n)
  refine (Complex.abs_re_le_norm _).trans ?_
  dsimp only
  by_cases hx : 0 ≤ (n:ℤ)+1+x ∧ (n:ℤ)+1+x ≤ edges n
  · let j : Fin (edges n+1) := ⟨((n:ℤ)+1+x).toNat,by omega⟩
    have hj : (j.val:ℤ) = n+1+x := by unfold j; simp only; omega
    have hi : i.val = n+1 := rfl
    have hr : (x : ℝ) = (j.val:ℝ)-i.val := by exact_mod_cast (show x = (j.val:ℤ)-i.val by omega)
    rw [← hj,spinAt_loc,hr]
    have h₁ := norm_loc_op_le i q
    have h₂ := norm_loc_op_le j p
    have h₀ : C ≤ C+2 := by linarith
    rcases lt_trichotomy (i.val:ℝ) j.val with h|h|h
    · rw [abs_of_pos (sub_pos.mpr h),show (C+2)*‖q‖*‖p‖*Real.exp (-(κ*((j.val:ℝ)-i.val))) =
        (C+2)*Real.exp (-(κ*((j.val:ℝ)-i.val)))*‖q‖*‖p‖ by ring]
      exact (he _ _ _ _ h (loc_avoid i (by exact lt_irrefl _) q) (loc_avoid j (by exact lt_irrefl _) p)).trans
        (by gcongr)
    · rw [h,sub_self,abs_zero,mul_zero,neg_zero,Real.exp_zero,mul_one]
      exact (norm_connected K 1 (hψ.exponent s _) (loc i q) (loc j p)).trans (by gcongr; linarith)
    · rw [abs_of_neg (sub_neg.mpr h),neg_sub,show (C+2)*‖q‖*‖p‖*Real.exp (-(κ*((i.val:ℝ)-j.val))) =
        (C+2)*Real.exp (-(κ*((i.val:ℝ)-j.val)))*‖p‖*‖q‖ by ring]
      exact (he.reverse h (loc_avoid j (by exact lt_irrefl _) p) (loc_avoid i (by exact lt_irrefl _) q)).trans
        (by gcongr)
  · rw [spinAt_outside p hx,connected,Matrix.mul_zero,gibbs_zero_matrix,mul_zero,sub_zero,norm_zero]
    positivity

end Boundary

end Kpz.ThermalOrder
