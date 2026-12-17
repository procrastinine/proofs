import Kpz.ThermalPressure.SpeedJet
import Kpz.ThermalPressure.WeightOrigin

/-!
# Green weights for every physical hierarchy line
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}
variable {k : ℕ} {i : RowIndex k} {L : Line Q m} {D : ℝ}

variable {site : RowIndex k} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    {rows : RowIndex k → SpectralRow Q} {b : ℂ} {A : ∀ i, Rep G (rows i).Aux}
    {r C t : ℝ}


lemma ratios_origin (ha : L.a = 0) (rows : RowIndex k → SpectralRow Q) :
    ratios L rows 0 = 1 := by
  funext i z
  apply Row.boundary
  simp only [Curve.row,SpectralRow.curve,Complex.ofReal_zero,zero_smul,add_zero,
    entrance,ha,ThermalDefect.response,Finsupp.support_zero,Finset.sum_empty,map_zero,
    centred]
  change (0 : Term (rows i).Aux (d^m)) - ntr (0 : Term (rows i).Aux (d^m)) • 1 = 0
  rw [ntr_zero,zero_smul,sub_zero]

lemma tilt_origin (ha : L.a = 0) (rows : RowIndex k → SpectralRow Q) (M : Family k) :
    tiltJet (ratios L rows) M L.a L.b 0 0 = 0 := by
  have h₀ : jets (ratios L rows) 0 0 = 0 := by
    funext i z
    change Complex.log (ratios L rows 0 i z) = 0
    rw [ratios_origin ha];simp
  rw [tiltJet,h₀,show affineJet L.a L.b 0 0 = 0 by
    change L.a + (0:ℝ) • L.b = 0;rw [ha,zero_smul,add_zero]]
  funext i z
  simp [charge,rationalSource,hor,ver]

lemma probability_origin (ha : L.a = 0) (rows : RowIndex k → SpectralRow Q) (M : Family k) :
    mixedWeight (tiltJet (ratios L rows) M L.a L.b 0 0) = priorWeight := by
  rw [tilt_origin ha]
  funext i z
  simp [mixedWeight,increment,rate,expm]

variable {u : ℕ} (h : ∀ i, Chart (rows i) (A i) i u)
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (hm : SourceModel site atoms edge) (hl : SiteLaw rows (siteSource site atoms edge))

include h ht hm hl

theorem chart_weights (L : Line Q m) (t : ℝ) :
    let Y := tiltJet (ratios L rows) (siteSource site atoms edge) L.a L.b t
    WeightLaw (mixedWeight (Y 0)) (Y 0) 1 (speed site L b t : ℂ) ∧
    WeightLaw (mixedWeight (Y 0)) (Y 1) 0 ((deriv (speed site L b) t : ℝ) : ℂ) := by
  have hg := chart_probability h ht hm hl L t
  have hp := tiltJet_smooth (hl.regular L) hm L.a L.b t
  obtain ⟨hv,hd⟩ := tiltJet_balance (a:=L.a) (c:=L.b) (hl.regular L) hm
    (hl.equation L) (chart_width h ht hm hl L t 0) (chart_width h ht hm hl L t 1)
  let F := tiltJet (ratios L rows) (siteSource site atoms edge) L.a L.b t 1
  exact ⟨⟨hg,hp,tiltJet_regular (hl.regular L) hm _ _ _ _,chart_green h ht hm hl L t 0,hv⟩,
    ⟨hg,hp,tiltJet_regular (hl.regular L) hm _ _ _ _,chart_green h ht hm hl L t 1,
      by rw [show species F 0 = F by funext i; simp [species]]; exact hd⟩⟩


end Kpz.ThermalPressure
