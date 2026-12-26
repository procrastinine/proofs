import Kpz.ThermalCurrent.VertexLaurentRealization
import Kpz.ThermalRegister.CutStartCurrent

/-!
# Start the recursion with the thermal current and an empty train
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}


namespace Network

variable {W : Network (T.rows Q)}

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport Kpz.Setting

variable {c : Flows} [NeZero m] {η : Bond (d^m)} {R : Gate α (d^m)} {S : Gate β (d^m)}
    {U : Train η R} {U₁ : Train η S}


open Powers Kpz.ThermalState Filter Topology

variable {a M i r J : ℕ} {b w : ℝ}
    {G' : GibbsLimit η b} {x : G'.form.H} {F : ℕ → G'.form.H →L[ℂ] G'.form.H}
    {Y : Mat (Cfg d (m*2))} {B' : Budget η b}


variable {v : One (d^m)}

lemma rawCut_empty (W : Network (T.rows Q)) (Y : Obs (d^m) 2) (n : ℕ) :
    rawCut (Gate.unitGate (d^m))
      (W.raw ((cellMap d m 2).symm Y) ([] : List (List (Slot (T.rows Q) Unit)))) n =
      siteHom Unit (Cfg (d^m) (edges n+1)) (padL (d^m) 0 (edges n+1) (n+1) 2 Y) := by
  rw [raw,rawCut,packPair_site]
  simp only [cutPair,Gate.Rg,Gate.unitGate,map_one,turnBy,conjTranspose_one,
    one_mul,mul_one,AlgEquiv.apply_symm_apply]
  exact pad_site Y

/-- Starting an empty auxiliary list costs only the exponential truncation
error in the imaginary time average of the current. -/
lemma realize_initial (W : Network (T.rows Q)) (G' : GibbsLimit η b) (hc : η.Conserves v)
    (hw : width c ≤ m) (a M : ℕ) :
    ∃ C : ℝ, ∀ B' : Budget η b, C ≤ B'.top → C ≤ B'.coeff →
    ∀ (F : ℕ → G'.form.H →L[ℂ] G'.form.H) (r : ℕ), 1 ≤ r → ∀ (w : ℝ) (J : ℕ),
    W.Realization G' F (G'.averagedCurrent v) ((cellMap d m 2).symm (η.jcur2 v)) c B'
      a M 0 r w J := by
  obtain ⟨C,_,hC⟩ := G'.start_current hc (q:=2) le_rfl
  refine ⟨C,?_⟩
  intro B' ht hd F r hr w J
  obtain ⟨A,ha,hs,hn,hp,hY,hx⟩ := hC r hr
  have hD : C * (1/2)^r ≤ B'.dual r := mul_le_mul_of_nonneg_right hd (by positivity)
  refine ⟨Unit,inferInstance,inferInstance,inferInstance,_,Train.unit η,[],A,
    Coherent.empty W η hw,Ranked.empty a M r,?_,?_,?_⟩
  · simp [Train.unit,Budget.spent]
  · rw [suffix_zero,prodOp]
    refine ⟨ha,hs,?_,?_⟩
    · intro z ε hε
      filter_upwards [hx z ε hε] with n hh
      exact hh.trans (add_le_add (add_le_add le_rfl hD) le_rfl)
    intro ε hε
    filter_upwards [eventually_ge_atTop r] with n hh
    rw [rawCut_empty]
    exact (hY n (by omega)).trans (hD.trans (le_add_of_nonneg_right hε.le))
  rw [size_zero,show B'.amount a M 0 r = 0 by simp [Budget.amount]]
  exact Train.Corrected.initial ⟨hs,hn.mono ht,fun t => (hp t).mono hD⟩

lemma Realization.iterate (h : W.Realization G' F x Y c B' a M 0 r w J)
    (hR : B'.Range a M r J) (hr : W.RawAt a M r Y B'.raw)
    (ht : ∀ s ≥ r, W.SmallGate G' F c B'.gate s) :
    W.Realization G' F x Y c B' a M M r w J := by
  suffices hh : ∀ i ≤ M, W.Realization G' F x Y c B' a M i r w J from hh M le_rfl
  intro i hi
  induction i with
  | zero => exact h
  | succ i ih => exact (ih (by omega)).step hR hr hi (ht _ (levelAt_ge _ _ _ hR.radius))

end Network
end Laurent
end Kpz.ThermalCurrent
