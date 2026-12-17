import Kpz.ThermalPressure.LazyBare
import Kpz.ThermalPressure.LazyEstimate

/-!
# From a one-site spectral gap to exponential relaxation
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)

variable {U : ℝ} {Q : Matrix α α ℂ}

def loss (η : Bond d) (β B : ℝ) :=
  (1 + 2*sitePrice η β B) * splitCost η β B ^ 2 + 1 + sitePrice η β B

lemma loss_ge (η : Bond d) (β B : ℝ) : 1 ≤ loss η β B := by
  have hp := sitePrice_pos η β B
  unfold loss
  linarith [show 0 ≤ (1+2*sitePrice η β B)*splitCost η β B^2 by positivity]

private lemma absorb {x d t w a c ε u : ℝ} (hu : 1 ≤ u) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (m : ℕ)
    (hw : w ≤ c*(((m:ℝ)+1)*t+d)+ε)
    (hx : x ≤ w + a*u * (t + 2*w + ε)) :
    x ≤ ((1+2*a)*c + 1 + a)*u*d +
          (((1+2*a)*c + 1 + a)*u*((m:ℝ)+1))*t + (1+3*a*u)*ε := by
  have hu0 : 0 ≤ u := by linarith
  have hs := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+2*a*u by positivity)
  have hz : 0 ≤ (u-1)*c*(((m:ℝ)+1)*t+d) := by
    have : 0 ≤ u-1 := by linarith
    positivity
  linarith [show 0 ≤ u*(1+a)*d by positivity,
    show 0 ≤ u*((m:ℝ)+1)*t by positivity,show 0 ≤ a*u*m*t by positivity]

lemma coercive (h : T.FixedEnds) (hB : T.B ≤ B) (hU : 1 ≤ U) (g : Bounds T β B r V M)
    (hg : ∀ᶠ n in atTop, normalizedHS (registerMean η β (V n)) ≤
      U * normalizedHS (defect R (registerMean η β (V n)))) (m : ℕ) :
    Coercive T β m V (loss η β B * U) (loss η β B * U * ((m:ℝ)+1)) := by
  intro ε hε
  have hs := (sitePrice_pos η β B).le
  have hu : 0 ≤ U := zero_le_one.trans hU
  let c := 1 + 3 * sitePrice η β B * U
  have hc : 0 < c := by unfold c; positivity
  have hp : 0 < ε/c := by positivity
  filter_upwards [hg,distance h hB g m hp,bare_difference h hB g hp] with n hn hw ht
  have he := (register_gap T β hB n hu hn).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hx := T.rms_add β n (V n - bare η β (V n)) (bare η β (V n))
  rw [sub_add_cancel] at hx
  have hh := absorb hU (T.rms_nonneg _ _ _) (T.rms_nonneg _ _ _) hs
    (sq_nonneg _) m hw (hx.trans (add_le_add le_rfl he))
  rw [mul_div_cancel₀ ε hc.ne'] at hh
  exact hh

/-- The orbit only needs to avoid small one-site displacements after
taking the free thermal expectation of the physical sites. -/
def HasGap (T : Train η R) (β : ℝ) (Q : Matrix α α ℂ) (U : ℝ) : Prop :=
  ∀ r j, ∀ᶠ n in atTop,
    let Z := registerMean η β (iterateCut T β Q r j n)
    normalizedHS Z ≤ U * normalizedHS (defect R Z)

theorem relax_of_gap (h : T.FixedEnds) (hB : T.B ≤ B) (hU : 1 ≤ U)
    (hm : 1 ≤ m) (hsmall : loss η β B * U * tailRate η β B m ≤ 1/8)
    (hg : HasGap T β Q U) {x : G.form.H}
    (hc : ∀ w ∈ leftLocal d, Tested T G (Train.register d Q) x w) :
    Relaxed G x (splitCost η β B * normalizedHS Q)
      (loss η β B * U * ((m:ℝ)+1)) := by
  have hl := one_le_mul_of_one_le_of_one_le (loss_ge η β B) hU
  apply relax h _ hc
  refine estimate h hB (initial_mass T β hB Q) (zero_lt_one.trans_le hl)
    (one_le_mul_of_one_le_of_one_le hl (by simp)) hm hsmall ?_
  exact fun r i hi => coercive h hB hU hi (hg r i) _

end HalfLine

end Kpz.ThermalPressure

