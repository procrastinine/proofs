import Kpz.Headline.TraceModel
import Kpz.Profile.WaveUniformClockLimit
import Kpz.Profile.WaveMomentumFinite

/-!
# From measured rows to spatial covariances

The cost and covariance identities survive a change to a jointly
measurable version. Agreement is needed only at one label at a time,
because each rectangular test uses a finite number of labels.
-/

noncomputable section

open Real Matrix Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {d : ℕ} [NeZero d] {q Q : Matrix (Fin d) (Fin d) ℂ}
  {F G : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

structure Version (D : Cut Ω) (F G : Ω → Fin (d-1) → ℝ × ℝ → ℂ) : Prop where
  unit : ∀ y i z, ‖G y i z‖ = 1
  measurable : ∀ i, Measurable (fun z : Ω × (ℝ × ℝ) => G z.1 i z.2)
  agrees : ∀ i z, z.1 ∈ Ioc (0:ℝ) 1 → ∀ᵐ y ∂D.ν, F y i z = G y i z

namespace Version

variable (h : Version D F G)
include h

lemma isometry (hf : Isometry D F Q) : Isometry D G Q := by
  intro m a r L M hn hi hr
  obtain ⟨h₁,h₂⟩ := hf m a r L M hn hi hr
  have he : distance F a r L M =ᵐ[D.ν] distance G a r L M := by
    filter_upwards [ae_all_iff.mpr (fun i => h.agrees (a i) ((r i).r,(r i).v)
      ⟨(r i).positive,hr i⟩)] with y hy
    unfold distance
    simp_rw [hy]
  exact ⟨h₁.congr he,(integral_congr_ae he.symm).trans h₂⟩

omit [NeZero d] in
lemma gram {L : ℝ} (hf : Gram D F L) : Gram D G L := by
  intro K hk i z hz
  obtain ⟨hi,hr⟩ := hf K hk i z hz
  have he : (fun y => 1-(F y i z).re) =ᵐ[D.ν.restrict (annulus D K)]
      (fun y => 1-(G y i z).re) := by
    filter_upwards [ae_restrict_of_ae (h.agrees i z hz)] with y hy
    rw [hy]
  exact ⟨Integrable.congr hi he,(integral_congr_ae he.symm).le.trans hr⟩

end Version

namespace Model

open Angular.RankOne
variable [NeZero (d-1)] (h : Model D F q)

include h

theorem clock {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ∃ P : ℕ → Board d, (∀ j, (P j).Fits 0 1 t u (1/((j:ℝ)+1))) ∧
      Tendsto (fun j => (P j).rect.covariance) atTop (𝓝 (Clock.covariance D t u)) := by
  obtain ⟨_,hh,ht'⟩ := normalize_probe h.hermitian h.traceless
  exact h.source.classical.clock h.dimension h.source.regular hh ht' h.moment
    h.source.origin h.stationary h.measurable h.scale h.cost ht hu

theorem cut_finite (H : Data D d) : D.Finite :=
  H.cut_finite (by exact_mod_cast h.dimension) h.measurable h.scale h.cost

end Model

end Kpz.Headline.Static
