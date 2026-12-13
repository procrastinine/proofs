import Kpz.Headline.TwoObservations
import Kpz.Headline.OpenSeparation
import Kpz.Headline.TraceMoment

/-!
# Comparing the profiles at a fixed number of colours

Only two real numbers are needed from the rectangle limit. The connection
to the microscopic evolution also uses just two limits, both of weighted
sums of ordinary open-chain traces. In particular no convergence of a
joint spectral law, or identification of a conditional frequency, is
required by this argument.
-/

noncomputable section

open Set Matrix Filter
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Reference

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {C f w : ℝ → ℝ}
  {S : ℕ → Type*} [∀ m, MeasurableSpace (S m)]
  {D : ∀ m, Cut (S m)} {Z : ℝ → ℝ → ℝ}

lemma reference_heights (hF : Shape f) (hf : ∀ y, 0 ≤ f y) (hc : ColourLaw (potential f 1))
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w) :
    ReferenceHeights (potential f 1) w := by
  obtain ⟨ha,hb,hr,hw₀,hwr⟩ := inputs hF hf hc hW hw hk
  exact ⟨ha,hb,hr,hW,hw,hw₀,hwr,(hk.four hW hw).2.le⟩

theorem measured_separation (hd : 10 ^ 250 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hr : ReferenceHeights C w) (hi : 0 ≤ C (7*C 0/5)) (he : Effective D Z)
    (hz : ∀ x, x = 0 ∨ x = 7*C 0/5 →
      Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (C x)))
    (hm : ∀ c, Thermodynamic q c → ∀ x, x = 0 ∨ x = 7*C 0/5 →
      Tendsto (fun N => height c N x) atTop (𝓝 ((D d).limitNorm x^2))) :
    Excludes q w := by
  have hdim : Large d := Threshold.of_nat hd
  have hd' : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hdim.ten])
  have hc : 0 < C 0 := by linarith only [hr.lower]
  have hu : C (7*C 0/5) ≤ 3.045 := by
    have h := (div_le_iff₀ hc).mp hr.inner
    linarith only [h,hr.upper]
  apply two_observations hd' hh hn ht hr
  intro c ht'
  exact ⟨_,_,lt_of_le_of_lt (he.root hdim (by norm_num) (hz 0 (.inl rfl)) hc.le
    (by linarith only [hr.upper])) (by norm_num),
    lt_of_le_of_lt (he.root hdim (by constructor <;> linarith only [hr.lower,hr.upper])

      (hz _ (.inr rfl)) hi hu) (by norm_num), hm c ht' _ (.inl rfl), hm c ht' _ (.inr rfl)⟩

/-- The radius used for the two measurements can be fixed before testing
any width. In the conclusion all sufficiently large radii work. -/
theorem finite_measurements (hd : 10 ^ 250 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0)
    (hF : Shape f) (hf : ∀ y, 0 ≤ f y) (hc : ColourLaw (potential f 1))
    (hW : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : KpzLaw w)
    (he : Effective D Z)
    (hz : ∀ x, x = 0 ∨ x = 7*potential f 1 0/5 →
      Tendsto (fun u => Z u x) (𝓝[>] 0) (𝓝 (potential f 1 x)))
    (hm : ∀ x, x = 0 ∨ x = 7*potential f 1 0/5 →
      Tendsto (fun N => finiteMoment q ⌈128*N^3⌉₊ N x) atTop (𝓝 ((D d).limitNorm x^2))) :
    Excludes q w ∧ ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, 128*N^3 ≤ n →
      BandGap (finiteRescaled q n N) w := by
  have hdim : Large d := Threshold.of_nat hd
  have hd' : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [hdim.ten])
  have h := measured_separation hd hh hn ht (reference_heights hF hf hc hW hw hk)
    (potential_nonneg hf _ _) he hz (fun _ hs x hx =>
      (hs.moment_limit hd' hh hn ht x (n:=fun N => ⌈128*N^3⌉₊)
        (.of_forall fun _ => Nat.le_ceil _)).mp (hm x hx))
  exact ⟨h,h.finite hd' hh hn ht⟩

end Kpz.Headline
