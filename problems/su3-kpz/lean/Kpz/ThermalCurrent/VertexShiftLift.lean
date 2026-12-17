import Kpz.ThermalCurrent.VertexShiftWaveMap
import Kpz.ThermalRegister.CutLift

/-!
# Register inclusions preserve wave estimates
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


open Laurent

lemma advance_lift (f : Emb α γ) (X : Joint α d (n+1)) :
    advanceJoint γ d n (extendStar _ f X) = extendStar _ f (advanceJoint α d n X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rfl

lemma advanceCut_lift (f : Emb α γ) (R : Gate α d) (X : Joint α d (edges n+1)) :
    advanceCut (liftGate f R) n (extendStar _ f X) = extendStar _ f (advanceCut R n X) := by
  rw [advanceCut,advanceCut,lift_turn,lift_vertex,star_adj,advance_lift]

lemma lift_comm (f : Emb α γ) {i : Fin n} {X : Joint α d n}
    (h : (SU α i).Comm X) : (SU γ i).Comm (extendStar _ f X) := by
  intro u v
  have he := congrArg (extendStar _ f) (h u v)
  simpa only [SU_E,map_mul,extendStar_site] using he

lemma Middle.lift {X : Joint α d (edges n+1)} (h : Middle n r X) (f : Emb α γ) :
    Middle n r (extendStar _ f X) :=
  fun b i hi => lift_comm f (h b i hi)

lemma Half.lift {b : Bool} {X : Joint α d n} (h : Half b k X) (f : Emb α γ) :
    Half b k (extendStar _ f X) :=
  fun i hi => lift_comm f (h i hi)

lemma LocalCut.lift {A : CutSeries α d} (h : LocalCut A) (f : Emb α γ) :
    LocalCut (fun n => extendStar _ f (A n)) := by
  obtain ⟨⟨r,hr⟩,⟨D,hD⟩⟩ := h
  exact ⟨⟨r,hr.mono fun _ hn => hn.lift f⟩,⟨D,hD.mono fun _ hn =>
    (NonUnitalStarAlgHom.norm_apply_le _ _).trans hn⟩⟩

end Auxiliary

namespace Train
open Laurent

variable [Nonempty α] [Nonempty γ] {U : Train η R} {A : CutSeries α d}
    {D k' : ℝ} {b : Bool} {N : ℕ}

lemma lift_rms (U : Train η R) (f : Emb α γ) (β : ℝ)
    (n : ℕ) (X : Joint α d (edges n+1)) :
    (U.lift f).rms β n (extendStar _ f X) = U.rms β n X := by
  rw [rms,rms,thermalNorm,thermalNorm,centre,centre,← star_adj,← map_mul,lift_expect]

theorem NormBound.lift (h : U.NormBound β A D) (f : Emb α γ) :
    (U.lift f).NormBound β (fun n => extendStar _ f (A n)) D := by
  intro ε hε
  simpa only [lift_rms] using h ε hε

theorem NormBound.wave_lift (h : U.NormBound β (waveCut R A k' N) D)
    (ha : LocalCut A) (f : Emb α γ) :
    (U.lift f).NormBound β
      (waveCut (liftGate f R) (fun n => extendStar _ f (A n)) k' N) D :=
  (h.lift f).eventually_eq (map_wave R (liftGate f R) (fun _ => extendStar _ f)
    (fun _ _ => advanceCut_lift f R _) ha k' N)

theorem HalfBound.of_lift (f : Emb α γ)
    (h : (U.lift f).HalfBound β b (fun n => extendStar _ f (A n)) D) :
    U.HalfBound β b A D := by
  intro ε hε
  filter_upwards [h ε hε] with n hn B hB
  have he := hn _ (hB.lift f)
  rw [lift_rms,centre,← star_adj,← map_mul,lift_expect] at he
  exact he

end Train
end Kpz.ThermalTransport
