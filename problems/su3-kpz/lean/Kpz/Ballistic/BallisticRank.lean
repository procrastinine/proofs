import Kpz.Ballistic.ExceptionalRank

/-!
# Ballistic rank for every rational bond

The classification of passing bonds gives either graded rows or
a quadratic ladder after a change of normalization. This change
preserves the physical field and the test observable. A nonzero
field always gives positive rank, and a one-dimensional center
determines the positive directions completely.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Drude

variable [NeZero d] {η : Bond d} {β : ℝ} {k : Two d} {σ : ℝ} {y : Fin N → ℝ}
open Kpz.Yangian.RootConstruction

lemma same_weight {ψ ψ' X X' : One d} (hp : Admissible η ψ) (hp' : Admissible η ψ')
    (β : ℝ) (he : ψ = ψ') (hx : X = X') :
    weight (hp.limit β) X = weight (hp'.limit β) X' := by
  subst ψ' X'
  rfl

theorem charged (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hp : V.act p ≠ 0) (β : ℝ) :
    ∃ w, 0 < spin (act_admissible he hi p) β V w := by
  have hd := Kpz.Experiment.two_le_of_traceless hp (V.trace_act p)
  obtain ⟨t,hpos,hs⟩ := rows_of_test hd (bond_herm he) hi hy hσ ht
  have ht' := Rescale.test hpos.ne' ht
  rw [← Rescale.observable hpos.ne' V y] at ht'
  let W := Rescale.representation V hpos.ne'
  have hn : W.act (t⁻¹ • p) ≠ 0 := (Rescale.observable hpos.ne' V p).trans_ne hp
  have hne : t⁻¹ • p ≠ 0 := fun he => hn (by rw [he,W.act_zero])
  have hi' := Rescale.invariant hpos.ne' hi
  obtain ⟨w,_,_,hw⟩ := normalized_charged hs he hi' (smul_ne_zero (inv_ne_zero hpos.ne') hy)
    ht' (mul_ne_zero (pow_ne_zero _ hpos.ne') hσ) (trace_constant hn) hne β
  refine ⟨t • w,hw.trans_eq ?_⟩
  exact same_weight (act_admissible he hi' (t⁻¹ • p)) (act_admissible he hi p) β
    (Rescale.observable hpos.ne' V p) ((Rescale.act hpos.ne' V w).trans (V.act_smul t w).symm)

theorem rank_bounds (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hp : V.act p ≠ 0) (β : ℝ) :
    1 ≤ rank (spin (act_admissible he hi p) β V) ∧
      rank (spin (act_admissible he hi p) β V) ≤ Module.finrank ℝ (center 𝔤 p) := by
  obtain ⟨_,hw⟩ := charged he hi hy ht hσ hp β
  exact ⟨rank_pos _ hw,rank_upper he hi hy ht p β⟩

theorem rank_one (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hp : V.act p ≠ 0) (hd : Module.finrank ℝ (center 𝔤 p) = 1) (β : ℝ) :
    rank (spin (act_admissible he hi p) β V) = 1 ∧
      ∀ v, 0 < spin (act_admissible he hi p) β V v ↔ v ⬝ᵥ p ≠ 0 := by
  obtain ⟨_,hw⟩ := charged he hi hy ht hσ hp β
  have hr := one_dimensional (range_le he hi hy ht p β) hd hw
  refine ⟨by rw [rank,hr,hd],fun v => ?_⟩
  rw [positive_iff_pair (spin_nonnegative _ _ _) hr]
  refine ⟨?_,fun hv => ⟨p,field_mem 𝔤 p,hv⟩⟩
  rintro ⟨w,hw,he⟩ hz
  let P : center 𝔤 p := ⟨p,field_mem 𝔤 p⟩
  have hn : P ≠ 0 := by
    intro h
    have hh : p = 0 := congrArg Subtype.val h
    exact hp (by rw [hh,V.act_zero])
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_ne_zero' _ hn).mp hd ⟨w,hw⟩
  have heq : r • p = w := congrArg Subtype.val hr
  apply he
  rw [← heq,dotProduct_smul,hz,smul_zero]

end Drude

end Kpz.Ballistic
