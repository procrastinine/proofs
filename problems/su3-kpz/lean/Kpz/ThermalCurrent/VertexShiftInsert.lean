import Kpz.ThermalCurrent.VertexShiftApprox

/-!
# Physical approximation through each type of register insertion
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


variable {G : GibbsLimit η β} {x : G.form.H} [Nonempty γ]
    {W : Train η S} {F : G.form.H →L[ℂ] G.form.H}
open Laurent

lemma Approximates.left (h : U.Approximates G A x D) (W : Train η S) (ha : LocalCut A) :
    (U.combine W).Approximates G (fun n => includeLeft S (n+2) (A n)) x D := by
  intro v
  have ht := (h v).left W (ha.sub (physicalLeft_site R v))
  have he : physicalLeft (R.stack S) v = fun n => includeLeft S (n+2) (physicalLeft R v n) :=
    funext (physical_left_stack R S v)
  rw [he]
  simpa only [DevBound,Pi.sub_apply,map_sub] using ht

lemma Approximates.lift (h : U.Approximates G A x D) (f : Emb α γ) (ha : LocalCut A) :
    (U.lift f).Approximates G (fun n => extendStar _ f (A n)) x D := by
  intro v
  have ht := (h v).lift f (ha.sub (physicalLeft_site R v))
  have he : physicalLeft (liftGate f R) v = fun n => extendStar _ f (physicalLeft R v n) := by
    funext n
    rw [physicalLeft,physicalLeft,lift_head,lift_turn,siteBox,siteBox,extendStar_site]
  rw [he]
  simpa only [DevBound,Pi.sub_apply,map_sub] using ht

lemma Approximates.right (h : U.Approximates G A x D) (g : W.Compresses G F)
    (ha : LocalCut A) :
    (W.combine U).Approximates G (fun n => includeRight S (n+2) (A n)) (F x) D := by
  intro v
  apply DevBound.closed
  intro ε hε
  obtain ⟨z,hz,hx⟩ := h.dense (show 0 < ε/2 by positivity)
  let Y : CutSeries (γ × α) d := fun n => includeLeft R (n+2) (physicalRight S z n)
  have h₁ : (W.combine U).DevBound β ((fun n => includeRight S (n+2) (A n)) - Y) (D+ε/2) := by
    have ht := hx.right W (ha.sub (physicalLeft_site R z))
    simpa only [DevBound,Pi.sub_apply,map_sub,physical_middle] using ht
  have h₂ : (W.combine U).DevBound β (Y - physicalLeft (S.stack R) v)
      ‖F (G.form.embed z) - G.form.embed v‖ := by
    have ht := W.transport_left U (A:=physicalRight S z - physicalLeft S v)
      (D:=physicalRight S z - physicalLeft S v)
      ((physicalRight_site S z).sub (physicalLeft_site S v))
      ((physicalRight_site S z).sub (physicalLeft_site S v)) (g.difference z v)
    apply DevBound.of_limit
    have hu := centred_norm (G:=G) (H:=(W.combine U).centre)
      (X:=fun n => includeLeft R (n+2) ((physicalRight S z - physicalLeft S v) n)) ht
    simpa only [Y,Pi.sub_apply,map_sub,physical_left_stack] using hu
  have hl := norm_sub_le_norm_sub_add_norm_sub (F (G.form.embed z)) (F x) (G.form.embed v)
  rw [norm_sub_rev _ (F x),← map_sub,g.isometric] at hl
  exact (h₁.chain h₂).mono (by linarith)

lemma Approximates.centre_eq {R' : Gate α d} {W : Train η R'}
    (h : U.Approximates G A x D) (he : R = R') (hw : ∀ n, U.centre n = W.centre n) :
    W.Approximates G A x D := by
  subst R'
  intro v ε hε
  simpa only [hw] using h v ε hε

end Train
end Kpz.ThermalTransport
