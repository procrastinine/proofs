import Kpz.Profile.WaveUniformGridCost
import Kpz.Profile.WaveUniformGridPhase
import Kpz.Profile.WaveUniformCutLaw

/-!
# Comparing the fine and intermediate steps on the actual phase law

At a fixed dimension and a fixed observation point the grid size
is fixed first. We may then refine the line readings indefinitely.
This removes their phase and drift errors without changing the
bounds from the diagonal or the two endpoints.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n} {s : Fin m → RowLabel} {L M : List (Fin m)}
  {δ ε a b h t u R q l : ℝ}

open Kpz.Profile.UniformColour.Certificate.Segment Filter Set
open scoped Topology

variable {x : ℝ}


theorem Classical.intermediateLaw (h : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (hp : ∀ t, Measurable (D.p t)) (hscale : ScaleLaw D) (hc : Clock.UnitCost D)
    (hfin : D.Finite) (ho : Origin D F n) (hst : Stationary D F) (hd : Large n) :
    Kpz.Profile.UniformColour.Certificate.Segment.IntermediateLaw D n := by
  intro hcell x hx R v A hA
  obtain ⟨S⟩ := Sampling.exists_of_large hd hx
  have hl := ((h.cutLaw hn hf hq hz hm ho hst hp).disk hd).estimate hd
  let H := 1.1*log (2*n)+R^2*A+1.02*R*sharedCost n
  let E (δ : ℝ) := 4/R*(H + meanError n*δ) + panelError S δ
  have ht : Tendsto E (𝓝[>] (0:ℝ)) (𝓝 (4/R*H)) := by
    have hh : Continuous E := by unfold E panelError; fun_prop
    have he : 4/R*H = E 0 := by simp [E,panelError]
    rw [he]
    exact hh.continuousAt.continuousWithinAt
  rw [← phasePair_norm S hp]
  refine ge_of_tendsto ht ?_
  filter_upwards [Resolution.eventually S hd] with δ hδ
  obtain ⟨P⟩ := ho.panel hst hf hp S.k hd.fine.1.le (shared_geometry hd).2.1
    (S.time hd).le (finish_bounds hd hx).1 hδ.positive (hδ.mesh.trans hd.fine.2.2.2.2)
  have hh := h.grid_cost P hn hf hq hz hm hp hscale hc hfin hl hcell hd hx hδ hA
  have hu := ((P.phase hf hp).compare hh.1).2
  rw [abs_sub_comm] at hu
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hu)).trans (add_le_add_left hh.2 _)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
