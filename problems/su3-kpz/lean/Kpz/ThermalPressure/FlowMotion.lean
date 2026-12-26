import Kpz.ThermalPressure.OriginLaw
import Kpz.ThermalTransport.Parameter

/-!
# The dynamics of a second flow

The rows of a flow act on the thermal Hilbert space of its Gibbs state at parameter one. A second
flow `κ` can evolve observables in the same state. If its time evolution commutes with the rows,
both evolutions and all rows have a common spectral representation, and the time derivative of
the charge determines the frequency of the second flow on this spectrum. This is used for the
dynamics of a flow `c` in its Gibbs state at an inverse temperature `β`, which is the state of the
flow `β c` at parameter one. The construction does not require `β ≠ 0`.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open scoped Topology InnerProductSpace

namespace Kpz.ThermalPressure

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type}

/-- **A common spectral representation of two time evolutions.** The two equilibria have the same
translations. -/
theorem two_models (E E₂ : Equilibrium H) (hT : E₂.T = E.T) (R : ι → H →L[ℂ] H)
    (hu : ∀ i, R i ∈ unitary (H →L[ℂ] H)) (hr : ∀ i j, Commute (R i) (R j))
    (hs : ∀ i m, Commute (R i) (spatial E m)) (ht : ∀ i t, Commute (R i) (E.U t))
    (ht₂ : ∀ i t, Commute (R i) (E₂.U t)) (hc : ∀ s t, Commute (E.U s) (E₂.U t)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (A : Model E R ρ) (A₂ : Model E₂ R ρ),
      A₂.space = A.space ∧ A₂.row = A.row := by
  have hsp (m : ℤ) : spatial E₂ m = spatial E m := by unfold spatial; rw [hT]
  obtain ⟨X,h₁,h₂,h₃,ρ,⟨B⟩⟩ := model E₂ (Sum.elim R E.U)
    (by rintro (i | t); exacts [hu i,time_unitary E t])
    (by
      rintro (i | s) (j | t)
      · exact hr i j
      · exact ht i t
      · exact (ht j s).symm
      · change E.U s * E.U t = E.U t * E.U s
        rw [← E.group.add,add_comm,E.group.add])
    (by
      rintro (i | t) m
      · rw [hsp]; exact hs i m
      · rw [hsp]; exact (ContinuousLinearMap.ext (E.commute m t)).symm)
    (by rintro (i | s) t; exacts [ht₂ i t,hc s t])
  exact ⟨X,h₁,h₂,h₃,ρ,
    ⟨B.faithful,B.space,fun t => B.row (.inr t),fun i => B.row (.inl i),
      fun m => (B.shift m).trans (hsp m),fun t => B.action (.inr t),fun i => B.action (.inl i),hu⟩,
    ⟨B.faithful,B.space,B.time,fun i => B.row (.inl i),B.shift,B.evolution,
      fun i => B.action (.inl i),hu⟩,rfl,rfl⟩

end Joint

namespace Kernel
open Joint

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c κ : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ}

/-- The dynamics of the flow `κ` on the thermal Hilbert space of the Gibbs state of the flow `c`,
as an equilibrium dynamics that commutes with the rows. -/
structure Motion (X : Rows hS D R hc g v)
    (κ : Flows) where
  E : Equilibrium g.form.H
  shift : E.T = g.form.T
  core : ∀ a, g.form.embed a ∈ E.core
  derivative : HasDerivAt (fun t : ℝ => E.U t
    (cellCharge hS D hc g v))
    (flowVector hS D hc g v κ) 0
  rows : ∀ i u t, Commute (X.cut i u).T (E.U t)
  commute : ∀ s t, Commute (g.form.U s) (E.U t)

namespace Motion
variable {X : Rows hS D R hc g v} (Y : Motion X κ)

/-- The common spectral representation of the rows and of both evolutions. -/
theorem realize (hv : v ≠ 0) :
    ∃ (Ω : Type) (_ : TopologicalSpace Ω) (_ : CompactSpace Ω) (_ : T2Space Ω)
      (ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H))
      (A : Model g.equilibrium (X.family hv).operators ρ)
      (A₂ : Model Y.E (X.family hv).operators ρ), A₂.space = A.space ∧ A₂.row = A.row :=
  two_models g.equilibrium Y.E Y.shift _ (fun a => (X.family hv).unit a.1 a.2)
    (fun a b => (X.family hv).rows a.1 a.2 b.1 b.2)
    (fun a m => (X.family hv).spatial a.1 a.2 m)
    (fun a t => (X.family hv).time a.1 a.2 t) (fun a t => Y.rows a.1 a.2 t) Y.commute

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

/-- The frequency of the evolution is the frequency of the flow. -/
theorem isFrequency {ι' : Type*} {O : ι' → g.form.H →L[ℂ] g.form.H} (A : Model Y.E O ρ)
    (Dt : Transform ρ (cellCharge hS D hc g v))
    {ω : Ω → ℝ}
    (hω : ∀ t : ℝ, ∀ᵐ x ∂cyclicLaw ρ (cellCharge hS
      D hc g v), Complex.exp ((t:ℂ) * ω x * Complex.I) = A.time t x) :
    IsFrequency hS D Dt κ ω := time_symbol hω Y.derivative

end Motion

section Gibbs
variable {k N m : ℕ} [NeZero k] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin k)}
  (Q : RationalSquare V) {c : Flows} {β : ℝ}

/-- The energy density of a cell is linear in the flow. -/
lemma energy_multiple (hc : Periodic.width c + 1 ≤ m) (hb : Periodic.width (β • c) + 1 ≤ m) :
    (Q.cellEnergy hb).h = β • (Q.cellEnergy hc).h := by
  change toCfg ((Q.localTerm _).bond) = β • toCfg ((Q.localTerm _).bond)
  simp only [LocalTerm.bond,RationalSquare.localTerm,map_smul,← Finset.smul_sum]
  rw [← Complex.coe_smul,map_smul,toCfg_smul,Complex.coe_smul]

/-- The Gibbs state of the flow `c` at the inverse temperature `β`, as a state of the flow `β c`
at parameter one. -/
def gibbsState {hc : Periodic.width c + 1 ≤ m} (g : GibbsLimit (Q.cellEnergy hc) β)
    (hb : Periodic.width (β • c) + 1 ≤ m) : GibbsLimit (Q.cellEnergy hb) 1 :=
  g.absorb (energy_multiple Q hc hb)

/-- The dynamics of the flow `c` in this state. -/
def gibbsDynamics {hc : Periodic.width c + 1 ≤ m} (g : GibbsLimit (Q.cellEnergy hc) β)
    (hb : Periodic.width (β • c) + 1 ≤ m) : Equilibrium (gibbsState Q g hb).form.H :=
  g.absorbed (energy_multiple Q hc hb)

lemma gibbsDynamics_derivative {hc : Periodic.width c + 1 ≤ m} (g : GibbsLimit (Q.cellEnergy hc) β)
    (hb : Periodic.width (β • c) + 1 ≤ m) (a : Loc (k^m)) :
    HasDerivAt (fun t : ℝ => (gibbsDynamics Q g hb).U t ((gibbsState Q g hb).form.embed a))
      (∑ j ∈ c.support, (c j : ℂ) •
        (gibbsState Q g hb).form.embed (Origin.chargeVector Q m j a)) 0 :=
  g.absorbed_derivative (energy_multiple Q hc hb) (Origin.flow_derivative Q hc g a)

lemma gibbsDynamics_shift {hc : Periodic.width c + 1 ≤ m} (g : GibbsLimit (Q.cellEnergy hc) β)
    (hb : Periodic.width (β • c) + 1 ≤ m) :
    (gibbsDynamics Q g hb).T = (gibbsState Q g hb).form.T :=
  g.absorbed_shift (energy_multiple Q hc hb)

lemma gibbsDynamics_core {hc : Periodic.width c + 1 ≤ m} (g : GibbsLimit (Q.cellEnergy hc) β)
    (hb : Periodic.width (β • c) + 1 ≤ m) (a : Loc (k^m)) :
    (gibbsState Q g hb).form.embed a ∈ (gibbsDynamics Q g hb).core :=
  g.absorbed_core (energy_multiple Q hc hb) a

lemma gibbsDynamics_commute {hc : Periodic.width c + 1 ≤ m} (g : GibbsLimit (Q.cellEnergy hc) β)
    (hb : Periodic.width (β • c) + 1 ≤ m) (s t : ℝ) :
    Commute ((gibbsState Q g hb).form.U s) ((gibbsDynamics Q g hb).U t) :=
  g.absorbed_commute (energy_multiple Q hc hb) s t

end Gibbs

section GibbsMotion
variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {β : ℝ} {hc : Periodic.width c + 1 ≤ m}
  {hb : Periodic.width (β • c) + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) β}
  {v : Fin n → ℝ}

/-- A row at the inverse temperature `β` is defined by the same limits in both descriptions of
the state, so it commutes with the dynamics of the flow. -/
lemma gibbs_rows (X : Rows hS D R hb
      (gibbsState _ g hb) v) (hv : v ≠ 0) (i : RowIndex d) (u t : ℝ) :
    Commute (X.cut i u).T ((gibbsDynamics _ g hb).U t) := by
  obtain ⟨X',h',-⟩ := Channel.physical_cut
    (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (phases (R i) D hS (rank_bound i) (rank_bound site))
    (spin_count hS) (register_positive hS (R i))
    (spin_positive hS D) hc g
    ((spin hS D).act_ne_zero
      (spin_positive hS D) v hv) u
  exact g.absorbed_limit (energy_multiple _ hc hb) (X.realizes i u).action h'.action (X'.commute t)

/-- The dynamics of the flow `c` in its Gibbs state at the inverse temperature `β`. -/
def gibbsMotion (X : Rows hS D R hb
    (gibbsState _ g hb) v) (hv : v ≠ 0) : Motion X c where
  E := gibbsDynamics _ g hb
  shift := gibbsDynamics_shift _ g hb
  core a := gibbsDynamics_core _ g hb a
  derivative := gibbsDynamics_derivative
    (square D hS (rank_bound site)) g hb _
  rows i u t := gibbs_rows X hv i u t
  commute s t := gibbsDynamics_commute _ g hb s t

end GibbsMotion

end Kernel
end Kpz.ThermalPressure
