import Kpz.Profile.WaveAbelDensity
import Kpz.Profile.WaveAbelMass
import Kpz.Transport.BondFourier
import Kpz.LaxChain.Floor

/-!
# The Abel bound on the Brillouin zone

The half-sum of the identity and a translation has multiplier
(1+exp(−ik))/2. Decay of the corresponding moments bounds a
nonnegative spectral density near the origin.
-/
noncomputable section

open Complex Filter MeasureTheory Metric Set Kpz.Transport
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Abel

variable {a : ℝ → ℝ} {ρ B : ℝ}

def phase (k : ℝ) := Kpz.Setting.ph k 1

lemma phase_exp (k : ℝ) : phase k = Complex.exp (-(k:ℂ)*I) := by
  unfold phase Kpz.Setting.ph
  congr 1
  push_cast
  ring

lemma phase_norm (k : ℝ) : ‖phase k‖ = 1 := Kpz.Setting.norm_ph _ _

lemma phase_gap (k : ℝ) : ‖1-phase k‖ = Dk k := by
  rw [norm_sub_rev,phase_exp,norm_z_sub_one]

lemma phase_close (k t : ℝ) : ‖1-phase (-k)*phase t‖ ≤ dist t k := by
  have he : phase (-k)*phase t = phase (t-k) := by
    rw [phase_exp,phase_exp,phase_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,phase_gap,Real.dist_eq]
  exact Dk_le_abs _

theorem brillouin_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (ha : Integrable a brillouin)
    (hp : ∀ x, 0 ≤ a x)
    (hb : ∀ n, ‖moments brillouin a (mean phase) n‖ ≤ B/(1+ρ)^n) :
    ∀ᵐ k ∂brillouin, Dk k^2 ≤ ρ → a k ≤ 16*Real.pi*B/ρ := by
  have hm : Measurable phase := by simp only [funext phase_exp]; fun_prop
  have hd := density_bound (s := Ioc (-Real.pi) Real.pi) measurableSet_Ioc (by positivity : 0 < 2*Real.pi) ha
  filter_upwards [hd] with k hk hD
  have he : ‖1-phase (-k)‖^2 ≤ ρ := by
    rw [phase_gap,Dk_sq,Real.cos_neg,← Dk_sq]
    exact hD
  refine (hk (16*B/ρ) ?_).trans_eq (by ring)
  intro δ hδ hδ'
  have h := mass_bound hρ hρ' ha hp hm (fun x => (phase_norm x).le) hb
    (phase_norm (-k)) he hδ hδ' (show MeasurableSet (closedBall k δ) from measurableSet_closedBall)
    (fun t ht => (phase_close k t).trans (mem_closedBall.mp ht))
  exact h.trans_eq (by ring)

end Kpz.Profile.Cut.Abel
