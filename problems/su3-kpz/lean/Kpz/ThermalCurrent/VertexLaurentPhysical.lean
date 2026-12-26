import Kpz.ThermalCurrent.VertexLaurentWave
import Kpz.ThermalCurrent.VertexQuadraticControl
import Kpz.ThermalRegister.CellMultiplet
import Kpz.ThermalCells.CellRotations

/-!
# Realization of the wave estimate for arbitrary fixed-width flows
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


open Kpz.ThermalTransport.Auxiliary

lemma small_gate (W : Network (T.rows Q)) (hw : width c + 1 ≤ m) (hu : 1 ≤ W.u)
    (G' : GibbsLimit (Q.cellEnergy hw) b) :
    ∃ H : ℝ, 0 < H ∧ ∀ (F : ℕ → G'.form.H →L[ℂ] G'.form.H),
      (∀ᶠ s : ℕ in atTop, ∀ U : Train (Q.cellEnergy hw)
        (cellGate (((T.rows Q).register s).gate (W.u*s)) m), U.Compresses G' (F s)) →
      ∀ᶠ s : ℕ in atTop, W.SmallGate G' F c H s := by
  obtain ⟨H,hH,hg⟩ := Quadratic.cell_control T.positive (lt_of_lt_of_le (by norm_num) T.pos) Q
    (Nat.le_of_succ_le hw)
  refine ⟨H,hH,?_⟩
  intro F hF
  filter_upwards [hF,eventually_ge_atTop 1] with s hs h₁
  obtain ⟨U,hU,hh⟩ := W.coherent_single s hw
  obtain ⟨hp,he⟩ := hg (T.register s) h₁ (W.u*s)
    (le_mul_of_one_le_left (Nat.cast_nonneg s) hu)
  exact ⟨U,hh,hU.le.trans he,hp,hs U⟩

lemma current_eigen (Q : RationalSquare V) (hw : width c + 1 ≤ m) (v : Fin N → ℝ) :
    let Y := (cellMap d m 2).symm ((Q.cellEnergy hw).jcur2 (cellSpin (V.act v) m))
    physicalLap (generators V (m*2)) Y = (G.Cadj:ℂ) • Y := by
  have hX := cellCurrent_cas (Q.conserves_cell hw) (x:=0) (r:=2) le_rfl v
  simp only [cellCurrent_apply,padL_self] at hX
  exact hX

/-- At a fixed rapidity slope there is a family of bounds on every polynomial
range of packet lengths. The slope can simultaneously satisfy any additional
condition that holds for all sufficiently large slopes. -/
theorem wave_bound (T : Ladder V h) (Q : RationalSquare V)
    (hN : 0 < N) (hw : width c + 1 ≤ m)
    (G' : GibbsLimit (Q.cellEnergy hw) b) (v : Fin N → ℝ)
    (ha : 1 ≤ a) (hM : 1 ≤ M) {P : ℝ → Prop} (hP : ∀ᶠ u : ℝ in atTop, P u) :
    ∃ u : ℝ, P u ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (F : ℕ → G'.form.H →L[ℂ] G'.form.H),
        (∀ᶠ s : ℕ in atTop, ∀ U : Train (Q.cellEnergy hw)
          (cellGate ((T.register s).gate (u*s)) m), U.Compresses G' (F s)) →
        WaveEstimate G' F (G'.averagedCurrent (cellSpin (V.act v) m)) a M C := by
  obtain ⟨W,⟨hp,hu⟩,hr⟩ :=
    raw_bound (T.rows Q) hN G.Cadj_pos (m*2) a M (hP.and (eventually_ge_atTop 1))
  obtain ⟨H,hH,hg⟩ := W.small_gate hw hu G'
  obtain ⟨Z,hZ,hz⟩ := hr _ (current_eigen Q hw v)
  obtain ⟨C,hC,hc⟩ := W.wave_of_raw G' (Q.conserves_direction hw v)
    (Nat.le_of_succ_le hw) ha hM hH hZ hz
  exact ⟨W.u,hp,C,hC,fun F hf => hc F (hg F hf)⟩

end Network
end Laurent
end Kpz.ThermalCurrent
