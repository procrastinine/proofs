import Kpz.ThermalRegister.CutDual

/-!
# Invariance of half-space orthogonality

Uniform control against unit Gibbs-norm tests on the old space
passes to the new space. When the bound tends to zero this proves
orthogonality on the extended half, with no support restriction on
the vectors apart from the side condition on the tests.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

open Filter
open scoped Topology

namespace Train

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    {F : Gate (α × γ) d}
    (T : Train η R) (W : Train η S) {Z : Train η F} (β : ℝ) (b : Bool)

variable {A : CutSeries γ d} {M D : ℝ}

theorem insert_half_bound (hz : ∀ n, T.paired W b (edges n) (n+2) = Z.centre n)
    (ha : W.NormBound β A M) (hd : W.HalfBound β b A D) (hD : 0 ≤ D) :
    Z.HalfBound β b (fun n => insertSide R b (n+2) (A n)) (D * (T.pullPrice W β + 1)) := by
  intro ε hε
  let C := T.pullPrice W β + 1
  let δ := ε / (|M| + 1 + C)
  have hC : 0 < C := add_pos_of_nonneg_of_pos (T.pullPrice_nonneg W β) zero_lt_one
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [T.pull_dual W β b hz δ hδ,T.pull_rms W β b hz,ha 1 zero_lt_one,
    hd δ hδ] with n hn hb hm hd' B hB
  let X := T.pulled W β b n B
  have hx := hd' X (T.pulled_half W β b hB)
  have he := Z.rms_nonneg β n B
  have he₁ := (hn (A n) B).trans
    (mul_le_mul_of_nonneg_left (hm.trans (add_le_add_left (le_abs_self _) _)) (by positivity))
  have he₂ := hx.trans (mul_le_mul_of_nonneg_left (hb B) (by positivity))
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he₁ he₂).trans_eq ?_)
  change δ * Z.rms β n B * (|M| + 1) + (D+δ) * (C * Z.rms β n B) =
    (D*C + ε) * Z.rms β n B
  have hh : δ * (|M| + 1 + C) = ε := div_mul_cancel₀ _ (by positivity)
  linear_combination Z.rms β n B * hh

theorem insert_ortho (hz : ∀ n, T.paired W b (edges n) (n+2) = Z.centre n)
    (ha : W.NormBound β A M) (hd : W.HalfBound β b A 0) :
    Z.HalfBound β b (fun n => insertSide R b (n+2) (A n)) 0 := by
  simpa only [zero_mul] using T.insert_half_bound W β b hz ha hd le_rfl

theorem right_ortho (ha : W.NormBound β A M) (hd : W.HalfBound β true A 0) :
    (T.combine W).HalfBound β true (fun n => includeRight R (n+2) (A n)) 0 :=
  T.insert_ortho W β true (Z:=T.combine W) (fun _ => rfl) ha hd

theorem prepend_ortho (ha : W.NormBound β A M) (hd : W.HalfBound β false A 0) :
    (T.append W).HalfBound β false (fun n => insertSide R false (n+2) (A n)) 0 :=
  T.insert_ortho W β false (Z:=T.append W) (fun _ => rfl) ha hd

end Train
end Kpz.ThermalTransport
