import Kpz.Profile.WaveSegmentJump

/-!
# The rectangle left after removing the old stretch of an edge

Start with the old stretch and the perpendicular edge. After completing
this rectangle, its outgoing perpendicular edge has the original edge
law and is independent of the two fresh pieces. Appending those pieces
therefore gives a smaller rectangle with exactly the required law.
-/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement

open Square Square.Disk Square.Disk.Table Square.Resampling

variable {n : ℕ} [NeZero n]

private lemma base_law {h u y l : ℝ} :
    MeasurePreserving (fun p : Draw n => p.2.2) (drawLaw n h u y l) (pairLaw n y l) :=
  measurePreserving_snd.comp measurePreserving_snd

theorem fit_law (n : ℕ) [NeZero n] (e : Bool) {h u y l : ℝ}
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hy : 0 ≤ y) (hl : 0 ≤ l) :
    ∀ᵐ p ∂drawLaw n h u y l, Fits e p.2 p.1 (close e (plug e p)) := by
  have hf := (plug_law (n:=n) e hh hu hy l).quasiMeasurePreserving.ae
    (close_law e (add_nonneg hu (add_nonneg hh hy)) hl).2
  have hp : ∀ᵐ p ∂drawLaw n h u y l, Ready p.2.2.1 :=
    (measurePreserving_fst.comp base_law).quasiMeasurePreserving.ae (axis_ready n hy)
  have hd : ∀ᵐ p ∂drawLaw n h u y l, Ready p.2.1 :=
    (measurePreserving_fst.comp measurePreserving_snd).quasiMeasurePreserving.ae (axis_ready n hu)
  have hc : ∀ᵐ p ∂drawLaw n h u y l, Ready p.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae (axis_ready n hh)
  filter_upwards [hf,hp,hd,hc] with p hA hP hD hC
  exact ⟨hA.1,congrArg Prod.fst hA.2,congrArg Prod.snd hA.2,hP,hD,hC⟩

omit [NeZero n] in
private def couple (e : Bool) (p : Draw n) : Coupling n :=
  (appendEdge e p.2.1 p.1,close e p.2.2)

private lemma couple_law (e : Bool) {h u y l : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u)
    (hy : 0 ≤ y) (hl : 0 ≤ l) :
    MeasurePreserving (couple e) (drawLaw n h u y l)
      (intervalLaw n (update (fun _ => l) e (u+h)) e y) := by
  have hs := flip_preserving (axisLaw n u) (axisLaw n h) (pairLaw n y l)
  have ht := ((measurePreserving_prodAssoc (axisLaw n u) (axisLaw n h) (pairLaw n y l)).symm
    MeasurableEquiv.prodAssoc).comp hs
  have hm := ((axis_append n e hu hh).prod (close_law e hy hl).1).comp ht
  unfold intervalLaw
  rw [update_here,show update (update (fun _ => l) e (u+h)) e y =
    update (fun _ => l) e y by funext b; by_cases hb : b=e <;> simp [update,hb]]
  exact hm

omit [NeZero n] in
private lemma reassemble {e : Bool} {p : Draw n}
    (hA : (partialSquare e true (couple e p)).Factorization ∧
      ordered e (partialSquare e true (couple e p)) =
        ((couple e p).1,Table.edge (!e) true (couple e p).2))
    (hB : (close e p.2.2).Factorization ∧ ordered e (close e p.2.2) = p.2.2) :
    enlarged e (couple e p) = close e (plug e p) := by
  let P := partialSquare e true (couple e p)
  let Q := close e p.2.2
  have hc : (concatenate e P Q).Factorization := concat_factor hA.1 hB.1 (congrArg Prod.snd hA.2)
  have h₁ : Table.edge e false P = appendEdge e p.2.1 p.1 := congrArg Prod.fst hA.2
  have h₂ : Table.edge e false Q = p.2.2.1 := congrArg Prod.fst hB.2
  have h₃ : Table.edge (!e) false Q = p.2.2.2 := congrArg Prod.snd hB.2
  have ho : ordered e (concatenate e P Q) = plug e p := by
    rw [ordered,concat_along,concat_in,h₁,h₂,h₃,assoc,plug]
  rw [close,← ho,order_ordered,completeSquare_pair hc]
  rfl

theorem remainder_law (n : ℕ) [NeZero n] (e : Bool) {h u y l : ℝ}
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hy : 0 ≤ y) (hl : 0 ≤ l) :
    ∃ V : Draw n → Table n, MeasurePreserving V (drawLaw n h u y l)
      (timed n (update (fun _ => l) e (u+h))) ∧
      ∀ᵐ p ∂drawLaw n h u y l, ∀ z : ℂ, z ≠ 0 →
        remainder e p.2 p.1 (close e (plug e p)) z = wave e (V p) z := by
  have ht := update_nonneg (T:=fun _ => l) (fun _ => hl) e (add_nonneg hu hh)
  have hp := couple_law (n:=n) e hh hu hy hl
  obtain ⟨hv,hv'⟩ := interval_old n ht e true hy
  refine ⟨partialSquare e true ∘ couple e, hv.comp hp, ?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae hv',
    base_law.quasiMeasurePreserving.ae (close_law (n:=n) e hy hl).2] with p hA hB
  intro z hz
  have he : Table.edge e false (partialSquare e true (couple e p)) =
      appendEdge e p.2.1 p.1 := congrArg Prod.fst hA.2
  rw [Function.comp_apply,wave_out hA.1 e hz,← reassemble hA hB]
  simp only [remainder,onEdge,enlarged,concat_out,he]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement
