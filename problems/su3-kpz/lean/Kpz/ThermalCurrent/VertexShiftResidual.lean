import Kpz.ThermalCurrent.VertexShiftImage

/-!
# Keeping simultaneous estimates in the Gibbs norm and the finite-wave norm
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


/-- A common multiplier for the local part of the wave estimate. -/
def waveFactor (r J : ℕ) : ℝ := (2*r+1:ℝ) * Real.sqrt J

lemma waveFactor_nonneg (r J : ℕ) : 0 ≤ waveFactor r J := by unfold waveFactor; positivity

structure Residual (U : Train η R) (β : ℝ) (X : CutSeries α d)
    (r : ℕ) (k : ℝ) (J : ℕ) (D : ℝ) : Prop where
  middle : ∀ᶠ n in atTop, Middle n r (X n)
  norm : U.NormBound β X D
  wave : U.NormBound β (waveCut R X k J) (waveFactor r J * D)

structure CenteredCut (U : Train η R) (β : ℝ) (X : CutSeries α d)
    (r : ℕ) (M D : ℝ) : Prop where
  middle : ∀ᶠ n in atTop, Middle n r (X n)
  norm : U.NormBound β X M
  projections : ∀ b, U.HalfBound β b X D

def Corrected (U : Train η R) (β : ℝ) (X : CutSeries α d)
    (r : ℕ) (k : ℝ) (J : ℕ) (M D E : ℝ) : Prop :=
  ∃ Y, U.CenteredCut β Y r M D ∧ U.Residual β (X-Y) r k J E

variable {w H E E' : ℝ} {J K : ℕ}

lemma CenteredCut.local_cut (h : U.CenteredCut β A r M D) : LocalCut A :=
  U.localCut_of_middle β h.middle h.norm

namespace Residual

lemma local_cut (h : U.Residual β A r w J E) : LocalCut A :=
  U.localCut_of_middle β h.middle h.norm

lemma zero (U : Train η R) (β : ℝ) (r : ℕ) (k : ℝ) (J : ℕ) :
    U.Residual β 0 r k J 0 := by
  have hz : U.NormBound β 0 0 := by
    intro ε hε
    filter_upwards with n
    exact (U.rms_le β n 0).trans (by rw [norm_zero];positivity)
  refine ⟨Eventually.of_forall fun _ _ i _ => fun _ _ => by simp,hz,?_⟩
  rwa [← waveLinear_apply,map_zero,mul_zero]

lemma mono (h : U.Residual β A r w J E) (he : E ≤ E') : U.Residual β A r w J E' :=
  ⟨h.middle,h.norm.mono he,h.wave.mono (mul_le_mul_of_nonneg_left he (waveFactor_nonneg _ _))⟩

lemma add (h : U.Residual β A r w J E) (h' : U.Residual β Y r w J E') :
    U.Residual β (A+Y) r w J (E + E') := by
  refine ⟨(h.middle.and h'.middle).mono fun _ hn => hn.1.add hn.2,h.norm.add h'.norm,?_⟩
  rw [← waveLinear_apply,map_add,mul_add,waveLinear_apply,waveLinear_apply]
  exact h.wave.add h'.wave

lemma average {X : ℕ → CutSeries α d} (hK : 0 < K)
    (h : ∀ i < K, U.Residual β (X i) r w J E) :
    U.Residual β (avgCut K X) r w J E := by
  refine ⟨Middle.avg fun i hi => (h i hi).middle,NormBound.average hK fun i hi =>
    (h i hi).norm,?_⟩
  rw [waveCut_avg]
  exact NormBound.average hK fun i hi => (h i hi).wave

variable [Nonempty γ]

open Laurent

lemma lift (h : U.Residual β A r w J E) (f : Emb α γ) :
    (U.lift f).Residual β (fun n => extendStar _ f (A n)) r w J E :=
  ⟨h.middle.mono fun _ hn => hn.lift f,h.norm.lift f,h.wave.wave_lift h.local_cut f⟩

lemma right (h : U.Residual β A r w J E) (W : Train η S) :
    (W.combine U).Residual β (fun n => includeRight S (n+2) (A n)) r w J E :=
  ⟨h.middle.mono fun _ hn => hn.right S,h.norm.right W h.local_cut,
    h.wave.wave_right W h.local_cut⟩

lemma left (h : U.Residual β A r w J E) (W : Train η S) :
    (U.combine W).Residual β (fun n => includeLeft S (n+2) (A n)) r w J E :=
  ⟨h.middle.mono fun _ hn => hn.left S,h.norm.left W h.local_cut,
    h.wave.wave_left W h.local_cut⟩

end Residual

end Train
end Kpz.ThermalTransport
