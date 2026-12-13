import Kpz.Headline.TwoMeasurements
import Kpz.Profile.WaveSchurHeights

/-!
# Separation from the stationary law using the exact rectangle variance

The reference heights on the colour side follow from the polynomial
recursion. No limiting density, positivity or Lipschitz bound on that
side is required.
-/

noncomputable section

open Set Matrix Filter
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference
open Kpz.Profile.Schur.Rectangle Kpz.Profile.Schur.ComplexKernel

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {w : ℝ → ℝ}
  {S : ℕ → Type*} [∀ m, MeasurableSpace (S m)] {D : ∀ m, Cut (S m)}

theorem rectangle_heights (he : Effective D measurement)
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w) :
    ReferenceHeights colour w := by
  exact ⟨by linarith only [origin.1],by linarith only [origin.2],
    Kpz.Profile.Schur.Rectangle.inner he,hW,hw,by linarith only [hk.origin.1],
    (hk.ratio hW hw).1.le,(hk.four hW hw).2.le⟩

theorem rectangle_separation (hd : 10 ^ 250 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w) (he : Effective D measurement)
    (hm : ∀ x, x = 0 ∨ x = 7*colour 0/5 →
      Tendsto (fun N => finiteMoment q ⌈128*N^3⌉₊ N x) atTop (𝓝 ((D d).limitNorm x^2))) :
    Excludes q w ∧ ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n →
      BandGap (finiteRescaled q n N) w := by
  have hdim : Large d := Threshold.of_nat hd
  have hd' : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hdim.ten])
  have h := measured_separation hd hh hn ht (rectangle_heights he hW hw hk)
    (colour_nonneg inner_mem) he both (fun _ hs x hx =>
      (hs.moment_limit hd' hh hn ht x (n:=fun N => ⌈128*N^3⌉₊)
        (.of_forall fun _ => Nat.le_ceil _)).mp (hm x hx))
  exact ⟨h,h.finite hd' hh hn ht⟩

end Kpz.Headline
