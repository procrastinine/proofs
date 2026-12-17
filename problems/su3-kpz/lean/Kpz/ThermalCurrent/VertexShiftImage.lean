import Kpz.ThermalCurrent.VertexShiftConcordant

/-!
# Simultaneous physical and imaginary-time approximations of a cut observable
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


variable {G : GibbsLimit η β} {x : G.form.H}

structure Image (U : Train η R) (G : GibbsLimit η β) (A Y : CutSeries α d)
    (x : G.form.H) (r : ℕ) (D : ℝ) : Prop where
  local_cut : LocalCut A
  middle : ∀ᶠ n in atTop, Middle n r (A n)
  physical : U.Approximates G A x D
  imaginary : U.ImagBound β A Y D

namespace Image

variable [Nonempty γ] {W : Train η S}

lemma right {F : G.form.H →L[ℂ] G.form.H}
    (h : U.Image G A Y x r D) (hu : U.FixedEnds) (hy : LocalCut Y)
    (hp : W.Compresses G F) :
    (W.combine U).Image G (fun n => includeRight S (n+2) (A n))
      (fun n => includeRight S (n+2) (Y n)) (F x) r D :=
  ⟨h.local_cut.right S,h.middle.mono fun _ hn => hn.right S,
    h.physical.right hp h.local_cut,h.imaginary.right W hu hy⟩

lemma left (h : U.Image G A Y x r D)
    (hu : U.FixedEnds) (hy : LocalCut Y) (W : Train η S) :
    (U.combine W).Image G (fun n => includeLeft S (n+2) (A n))
      (fun n => includeLeft S (n+2) (Y n)) x r D :=
  ⟨h.local_cut.left S,h.middle.mono fun _ hn => hn.left S,
    h.physical.left W h.local_cut,h.imaginary.left W hu hy⟩

open Laurent

lemma lift (h : U.Image G A Y x r D) (f : Emb α γ) :
    (U.lift f).Image G (fun n => extendStar _ f (A n))
      (fun n => extendStar _ f (Y n)) x r D :=
  ⟨h.local_cut.lift f,h.middle.mono fun _ hn => hn.lift f,
    h.physical.lift f h.local_cut,h.imaginary.lift f⟩

lemma agree {R' : Gate α d} {U' : Train η R'} (h : U.Image G A Y x r D)
    (he : U.Concordant U') : U'.Image G A Y x r D :=
  ⟨h.local_cut,h.middle,he.approx h.physical,he.imag h.imaginary⟩

lemma average {X Z : ℕ → CutSeries α d} {f : ℕ → G.form.H} {K : ℕ} (hk : 0 < K)
    (h : ∀ i < K, U.Image G (X i) (Z i) (f i) r D) :
    U.Image G (avgCut K X) (avgCut K Z) ((K:ℂ)⁻¹ • ∑ i ∈ Finset.range K, f i) r D := by
  have hs := Middle.avg (X:=X) fun i hi => (h i hi).middle
  refine ⟨⟨⟨r,hs⟩,?_⟩,hs,Approximates.average hk fun i hi => (h i hi).physical,
    ImagBound.average hk fun i hi => (h i hi).imaginary⟩
  choose C hC using fun i : Fin K => (h i i.isLt).local_cut.bound
  refine ⟨‖(K:ℂ)⁻¹‖ * ∑ i, C i,?_⟩
  filter_upwards [eventually_all.mpr hC] with n hn
  rw [avgCut_apply,Network.avg,norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun i _ => hn i

end Image

end Train
end Kpz.ThermalTransport
