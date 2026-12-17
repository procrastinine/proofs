import Kpz.YangianEnergy.CellSpin

/-!
# Positive spin variance on a periodic chain

The cost of cutting a periodic interaction is uniform in length.
Applying the open-chain coercivity estimate therefore yields an
extensive lower bound on the periodic second moment of a total
traceless spin.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.Setting

variable {d n : ℕ} [NeZero d] {h : Two d} (hL : 4 ≤ n+1)

theorem ring_square_lower (hh : hᴴ = h) {K β : ℝ} (hk : ‖h‖ ≤ K) (X : ChainOp d (n+1)) :
    (gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) β (Xᴴ * X)).re ≤
      Seam.factor K (β/2)^4 * (gibbs (hamiltonian hL h) β (Xᴴ * X)).re := by
  have hh' := hamiltonian_star hL hh
  have ho := bondEnergy_herm (openBond hh) (univ : Finset (Fin n))
  have h₁ (i : Fin (n+1)) := (link_norm hL h i).trans hk
  have h₂ (i : Fin (n+1)) := (unwrap_norm hL h i).trans hk
  have he (i : Fin (n+1)) (hi : i ≠ Fin.last n) : link hL h i = unwrapped hL h i :=
    (ite_eq_right hi).symm
  refine square_comparison ho hh' (normalized_comparison ho hh'
    (weight_le_of_factor ho hh' ?_) (weight_le_of_factor hh' ho ?_)) X
  · rw [← open_sum hL hh]
    exact Seam.ratio _ _ _ ((norm_nonneg _).trans hk) (unwrap_band hL h)
      (link_band hL h h) h₂ h₁ (fun i hi => (he i hi).symm)
  · rw [← open_sum hL hh]
    exact Seam.ratio _ _ _ ((norm_nonneg _).trans hk) (link_band hL h h)
      (unwrap_band hL h) h₁ h₂ he

theorem ring_coercive (hh : hᴴ = h) (β : ℝ) {q : One d}
    (hq : trace q = 0) (hne : q ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ {L : ℕ} [NeZero L] (hl : 4 ≤ L),
      c * (L:ℝ) ≤ (gibbs (hamiltonian hl h) β ((charge q)ᴴ * charge q)).re := by
  let η := openBond hh
  let K := Seam.factor ‖h‖ (β/2)
  have hk : 0 < K := one_pos.trans_le (factor_one _ _ (norm_nonneg _))
  have hc := coercivityConstant_pos η β q hne
  refine ⟨coercivityConstant η β q / K^4, by positivity, ?_⟩
  intro L _ hl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have he := coercive η β q (univ : Finset (Fin (n+1))) (fun _ => 1) hq hne
  simp only [weightedSpin, one_smul, amplitudeSq, norm_one, one_pow, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, HZ_all] at he
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (K^4)]
  exact he.trans (ring_square_lower hl hh le_rfl (charge q))

end Kpz.Yangian.Periodic
