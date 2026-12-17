import Kpz.ThermalCurrent.VertexShiftRestriction

/-!
# Half-space dual bounds are stable under register algebra inclusions
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary

end Auxiliary
namespace Train

variable [Nonempty α] {U : Train η R} {A Y : CutSeries α d} {D M : ℝ} {b : Bool}


open Laurent

variable [Nonempty γ]

lemma lift_pair (U : Train η R) (f : Emb α γ) (β : ℝ) (n : ℕ)
    (B : Joint γ d (edges n+1)) (X : Joint α d (edges n+1)) :
    gibbs ((U.lift f).centre n) β (Bᴴ * extendStar _ f X) =
      gibbs (U.centre n) β (pullRegister (extendStar _ f) Bᴴ * X) := by
  rw [centre,centre,lift_cut,pullRegister_gibbs]

lemma pull_rms_lift (U : Train η R) (f : Emb α γ) (β : ℝ)
    (n : ℕ) (B : Joint γ d (edges n+1)) :
    U.rms β n (pullRegister (extendStar _ f) Bᴴ)ᴴ ≤ (U.lift f).rms β n B := by
  let X := (pullRegister (extendStar _ f) Bᴴ)ᴴ
  change U.rms β n X ≤ _
  have h := (U.lift f).rms_pair β n B (extendStar _ f X)
  rw [lift_pair,lift_rms,show pullRegister (extendStar _ f) Bᴴ = Xᴴ from
    (conjTranspose_conjTranspose _).symm] at h
  have he := (Complex.re_le_norm _).trans h
  rw [← rms_sq,sq] at he
  rcases (U.rms_nonneg β n X).eq_or_lt with hx|hx
  · exact hx.symm.le.trans ((U.lift f).rms_nonneg β n B)
  exact le_of_mul_le_mul_right he hx

theorem HalfBound.lift (h : U.HalfBound β b A D) (hD : 0 ≤ D) (f : Emb α γ) :
    (U.lift f).HalfBound β b (fun n => extendStar _ f (A n)) D := by
  intro ε hε
  filter_upwards [h ε hε] with n hn B hB
  have he := hn _ (hB.star.pull f).star
  rw [conjTranspose_conjTranspose] at he
  rw [lift_pair]
  exact he.trans (mul_le_mul_of_nonneg_left (U.pull_rms_lift f β n B) (by positivity))

end Train
end Kpz.ThermalTransport
