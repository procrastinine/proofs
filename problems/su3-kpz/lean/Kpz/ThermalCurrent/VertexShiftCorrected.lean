import Kpz.ThermalCurrent.VertexShiftResidual

/-!
# Correction of an approximate cut and propagation through means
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


variable {w E E' C : ℝ} {J K : ℕ}

namespace Corrected

lemma initial (h : U.CenteredCut β A r M D) :
    U.Corrected β A r w J M D 0 := by
  exact ⟨A,h,by rw [sub_self]; exact Residual.zero U β r w J⟩

lemma enlarge (h : U.Corrected β A r w J M D E) (he : E ≤ E') :
    U.Corrected β A r w J M D E' := by
  obtain ⟨Y,hy,ht⟩ := h
  exact ⟨Y,hy,ht.mono he⟩

lemma update (h : U.Corrected β A r w J M D E) (hn : U.NormBound β A C)
    (hM : C+E ≤ E') :
    U.Corrected β A r w J E' D E := by
  obtain ⟨Y,hy,ht⟩ := h
  refine ⟨Y,⟨hy.middle,?_,hy.projections⟩,ht⟩
  have hh : U.NormBound β (A-(A-Y)) (C+E) := hn.sub ht.norm
  rw [sub_sub_cancel] at hh
  exact hh.mono hM

lemma average {X : ℕ → CutSeries α d} (hK : 0 < K)
    (h : ∀ i < K, U.Corrected β (X i) r w J M D E) :
    U.Corrected β (avgCut K X) r w J M D E := by
  choose! Z hz hX using h
  refine ⟨avgCut K Z,⟨Middle.avg fun i hi => (hz i hi).middle,
    NormBound.average hK fun i hi => (hz i hi).norm,
    fun b => HalfBound.average hK fun i hi => (hz i hi).projections b⟩,?_⟩
  rw [←avgCut_sub]
  exact Residual.average hK hX

lemma agree {R' : Gate α d} {U' : Train η R'} (h : U.Corrected β A r w J M D E)
    (he : U.Concordant U') : U'.Corrected β A r w J M D E := by
  obtain ⟨Y,hy,ht⟩ := h
  exact ⟨Y,⟨hy.middle,he.bound hy.norm,fun b => he.half (hy.projections b)⟩,
    ⟨ht.middle,he.bound ht.norm,he.wave ht.wave⟩⟩

open Laurent

lemma lift [Nonempty γ] (h : U.Corrected β A r w J M D E) (hd : 0 ≤ D) (f : Emb α γ) :
    (U.lift f).Corrected β (fun n => extendStar _ f (A n)) r w J M D E := by
  obtain ⟨Y,hy,ht⟩ := h
  refine ⟨fun n => extendStar _ f (Y n),⟨hy.middle.mono fun _ hn => hn.lift f,
    hy.norm.lift f,fun b => (hy.projections b).lift hd f⟩,?_⟩
  have hh := ht.lift f
  simp only [Pi.sub_apply,map_sub] at hh
  exact hh

end Corrected

end Train
end Kpz.ThermalTransport
