import Kpz.Profile.WaveSegmentBlock

/-!
# A replacement estimate for any number of intervals
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} [NeZero n] {l L u y r t h : ℝ} {e : Bool}


variable {f : Pair n → ℂ}

def atSplit (e : Bool) (f : Pair n → ℂ) (u y l : ℝ) :=
  loss (axisLaw n u) (pairLaw n y l) (f ∘ connect e)

lemma collapse (e : Bool) (hf : MemLp f 2 (pairLaw n l l)) (hl : 0 ≤ l) :
    loss (axisLaw n l) (axisLaw n l) f ≤ atSplit e f l 0 l := by
  have hc := concatenation (n:=n) e hl le_rfl l
  rw [add_zero] at hc
  have hh := hf.comp_measurePreserving hc
  let g := fun p : Span n => f (p.1,p.2.2)
  have hp := measurePreserving_snd (μ:=axisLaw n 0) (ν:=axisLaw n l)
  have hg : MemLp g 2 (spanLaw n l 0 l) :=
    hf.comp_measurePreserving ((MeasurePreserving.id _).prod hp)
  have he : f ∘ connect e =ᵐ[spanLaw n l 0 l] g := by
    have hz : ∀ᵐ p : Span n ∂spanLaw n l 0 l,
        ∀ A : Edge n, ∀ e, appendEdge e A p.2.1 = A ∧ appendEdge e p.2.1 A = A :=
      (measurePreserving_fst.comp measurePreserving_snd).quasiMeasurePreserving.ae (unit_law n)
    filter_upwards [hz] with p hp
    simp only [g,Function.comp_apply,connect,(hp p.1 e).1]
  rw [← loss_pull hf hp]
  change loss (axisLaw n l) (pairLaw n 0 l) g ≤ _
  unfold atSplit
  rw [loss_eq hh,loss_eq hg]
  apply le_of_eq
  apply integral_congr_ae
  have hm : mean (axisLaw n l) (f ∘ connect e) =ᵐ[pairLaw n 0 l] mean (axisLaw n l) g := by
    have hz : ∀ᵐ p : Pair n ∂pairLaw n 0 l,
        ∀ A : Edge n, ∀ e, appendEdge e A p.1 = A ∧ appendEdge e p.1 A = A :=
      measurePreserving_fst.quasiMeasurePreserving.ae (unit_law n)
    filter_upwards [hz] with p hp
    apply integral_congr_ae
    filter_upwards with x
    simp [connect,g,(hp x e).1]
  filter_upwards [he,measurePreserving_snd.quasiMeasurePreserving.ae hm] with p h₁ h₂
  rw [h₁,h₂]

lemma initial (e : Bool) (hf : MemLp f 2 (pairLaw n l l)) (hl : 0 ≤ l) :
    atSplit e f 0 l l ≤ 0 := by
  have hc := concatenation (n:=n) e le_rfl hl l
  rw [zero_add] at hc
  apply le_trans (loss_le (hf.comp_measurePreserving hc) hf)
  apply le_of_eq
  apply integral_eq_zero_of_ae
  have hu : ∀ᵐ p : Span n ∂spanLaw n 0 l l,
      ∀ A : Edge n, ∀ e, appendEdge e A p.1 = A ∧ appendEdge e p.1 A = A :=
    measurePreserving_fst.quasiMeasurePreserving.ae (unit_law n)
  filter_upwards [hu] with p hp
  simp [connect,(hp p.2.1 e).2]

lemma difference (e : Bool) (hf : MemLp f 2 (pairLaw n l l))
    (hu : 0 ≤ u) (hy : 0 ≤ y) (hh : 0 ≤ h) (he : u+h+y=l) :
    atSplit e f (u+h) y l ≤ atSplit e f u (h+y) l + price e f h u y l := by
  have hc := concatenation (n:=n) e (add_nonneg hu hh) hy l
  rw [he] at hc
  have hs := loss_split (axis_append n e hu hh) (hf.comp_measurePreserving hc)
  change atSplit e f (u+h) y l ≤ _ at hs
  simp only [Function.comp_apply,connect,assoc] at hs
  apply le_trans hs
  have h₁ := concatenation (n:=n) e hu (add_nonneg hh hy) l
  rw [← add_assoc,he] at h₁
  have h₂ := concatenation (n:=n) e hh hy l
  have hp := plug_law (n:=n) e hh hu hy l
  rw [← add_assoc,he] at hp
  exact add_le_add (loss_pull (hf.comp_measurePreserving h₁) h₂).le
    (loss_resample (hf.comp_measurePreserving hp))

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
