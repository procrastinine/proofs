import Kpz.ThermalCurrent.VertexShiftCenter

/-!
# Bounds under insertion at either end of a cut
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


variable {B C τ E ε ξ w : ℝ} {J j : ℕ}

/-- Common bound for the cost of removing the half-space projections after
inserting any part of a stack of total cost at most ξ. -/
def slicePrice (η : Bond d) (β B C : ℝ) (r : ℕ) (M D τ ξ : ℝ) : ℝ :=
  removal η β B C D (C * (D + (r * ξ + (1/2)^r) * M)) τ

lemma slicePrice_mono (hc : 0 ≤ C) (hm : 0 ≤ M) (he : ε ≤ ξ) :
    slicePrice η β B C r M D τ ε ≤ slicePrice η β B C r M D τ ξ := by
  unfold slicePrice removal
  gcongr

lemma Corrected.restore (h : U.Corrected β Y r w J M D τ)
    (hg : U.Residual β (A-Y) r w J E) : U.Corrected β A r w J M D (E+τ) := by
  obtain ⟨X,hx,hh⟩ := h
  have ht := hg.add hh
  rw [sub_add_sub_cancel] at ht
  exact ⟨X,hx,ht⟩

namespace Corrected

variable [Nonempty γ] {T : Train η S}

lemma right (h : U.Corrected β A r w J M D E)
    (hu : U.FixedEnds) (ht : T.FixedEnds) (he : T.B ≤ ε)
    (hx : j*ε ≤ ξ) (hb : U.B + j*ε ≤ B) (hc : EntryControl S ε)
    (g : WaveReady η β B C r J M D τ) :
    ((T.stackTrain j).combine U).Corrected β
      (fun n => includeRight (S.pow j) (n+2) (A n)) r w J M D
      (E + slicePrice η β B C r M D τ ξ) := by
  obtain ⟨Y,hy,hY⟩ := h
  obtain ⟨hh,ho⟩ := StackLeakage.right g.leakage ht hu he hb hc g.radius hy.middle hy.norm g.dual hy.projections
  have he' := (T.local_term 0 true).nonneg.trans he
  have hm := g.bound
  have hd := g.dual
  have hf : 0 ≤ C := zero_le_one.trans g.one
  have hB := (stack_limits he hb).2.2
  have hz := Residual.recenter (w:=w) ((ht.stackTrain j).combine hu) hB g
    (hy.middle.mono fun _ hn => hn.right (S.pow j)) (hy.norm.right (T.stackTrain j) hy.local_cut)
    (D':=C * (D + (r * (j*ε) + (1/2)^r) * M)) (by positivity) hh ho
  have hh' := hY.right (T.stackTrain j)
  simp only [Pi.sub_apply,map_sub] at hh'
  exact (hz.enlarge (slicePrice_mono hf hm hx)).restore hh'

lemma left (h : U.Corrected β A r w J M D E)
    (hu : U.FixedEnds) (ht : T.FixedEnds) (he : T.B ≤ ε)
    (hx : j*ε ≤ ξ) (hb : U.B + j*ε ≤ B) (hc : EntryControl S ε)
    (g : WaveReady η β B C r J M D τ) :
    (U.combine (T.stackTrain j)).Corrected β
      (fun n => includeLeft (S.pow j) (n+2) (A n)) r w J M D
      (E + slicePrice η β B C r M D τ ξ) := by
  obtain ⟨Y,hy,hY⟩ := h
  obtain ⟨hh,ho⟩ := StackLeakage.left g.leakage ht hu he hb hc g.radius hy.middle hy.norm g.dual hy.projections
  have he' := (T.local_term 0 true).nonneg.trans he
  have hm := g.bound
  have hd := g.dual
  have hf : 0 ≤ C := zero_le_one.trans g.one
  have hB := (stack_limits he hb).2.2
  rw [add_comm] at hB
  have hz := Residual.recenter (w:=w) (hu.combine (ht.stackTrain j)) hB g
    (hy.middle.mono fun _ hn => hn.left (S.pow j)) (hy.norm.left (T.stackTrain j) hy.local_cut)
    (D':=C * (D + (r * (j*ε) + (1/2)^r) * M)) (by positivity) hh ho
  have hh' := hY.left (T.stackTrain j)
  simp only [Pi.sub_apply,map_sub] at hh'
  exact (hz.enlarge (slicePrice_mono hf hm hx)).restore hh'

end Corrected

end Train
end Kpz.ThermalTransport
