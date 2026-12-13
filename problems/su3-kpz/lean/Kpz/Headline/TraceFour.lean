import Kpz.Headline.TraceDouble

/-!
# A spatial test for differences of two neighbouring phases

We compare two adjacent widths in the presence of a spatial translation.
Two extra windows at a much smaller width implement the translation. A
single comparison of the four independent lists then gives a bound for
both signs of the spatial phase.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Correlation

open Kpz.Profile.Cut.JointRows


open Anchor

variable {C : Cutoff} {N x t B K H R L δ y s u v : ℝ}
  {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {hb : UniformBounds C d B}
  {J₀ : JointRows hS q (normalizedProbe q) κ}

def pairFactor (L H K : ℝ) :=
  2*(windowRemainder L H 5 + 2*spaceFactor K*√(2*(8*windowRemainder L H 3)))

set_option maxHeartbeats 1800000 in
theorem four (ha : Access D F J₀) (h : Model D F q) (hf : Version D F G)
    (hc : J₀.VectorTheory hb H δ L) (hw : J₀.VectorApproximation C B 1 R K) (hK : 0 ≤ K)
    (hu : 4 < u) (hv : u ≤ v) (hv' : v ≤ 2*u) (hs : v ≤ s)
    (hn : s^L ≤ N) (hn' : s^R ≤ N) (hx : |x| ≤ 1) (ht : |t| ≤ 1) (hy : |y| ≤ 1) :
    let f := signal C G u⁻¹ x t * signal C G v⁻¹ (-x) (-t)
    let g := pull N (J₀.windowMean hb (inv_pos.mpr (by linarith : 0 < u)) N x t *
        J₀.windowMean hb (inv_pos.mpr (by linarith : 0 < v)) N (-x) (-t))
    |(∫ z, cos (y*D.p 0 z)*loss f z ∂D.ν) -
      ∫ z, cos (y*scaled N z)*loss g z ∂lattice κ N| ≤
       pairFactor L H K*s^(-(1/6:ℝ)) := by
  let _ := h.finite
  have hs' : 4 < s := by linarith
  have hs₀ : 0 < s := by linarith
  have huN : u^L ≤ N :=
    (Real.rpow_le_rpow (by linarith : 0 ≤ u) (hv.trans hs)
      (by linarith [hc.power.growth])).trans hn
  have w := hc.window hs' hn le_rfl (by linarith)
  have ha' := hc.scales _ hs' _ hn
  have hN : (s⁻¹)^(-R) ≤ N := by
    rwa [Real.inv_rpow hs₀.le,Real.rpow_neg hs₀.le,inv_inv]
  have hi := hf.isometry h.isometry
  obtain ⟨h₁,h₂⟩ := paired_probes hf hi hc hu huN hv hv' hx ht
  have hp := paired_dual hf hc hs' hn hu hv (by linarith : v ≤ 2*s) x t
  intro f g
  apply symmetrize
  intro z hz
  have hz' := hz.trans hy
  have hd : |z/2| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have ht' := window_dual hf hc hs' hn hs' (by linarith : s ≤ 2*s) (z/2) 0
  obtain ⟨hm,hj⟩ := spatial_pair ha h hf hw hK w hN hz'
  have hc' := (ht'.both ht').transfer hp hi (pairSize_one hc.one hs' s (z/2) 0)
    (pairSize_one hc.one hu v x t) ha'.test ha'.budget hc.one
    (four_budget hc hu hv hs hn hx ht hd) h₁ h₂ hm hj
  refine ⟨hc'.1,hc'.2.1,hc'.2.2.trans_eq ?_⟩
  rw [Real.inv_rpow hs₀.le,←Real.rpow_neg hs₀.le]
  unfold pairFactor
  ring

end Correlation
end Kpz.Headline.Static
