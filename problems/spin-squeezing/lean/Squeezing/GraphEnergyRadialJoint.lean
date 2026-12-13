module

public import Squeezing.GraphEnergyRadialMeasured

@[expose] public section

/-!
# Joint convergence to independent Gaussian energy and charge laws
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le system charge)
open MeanField Sharp
open Layer.Thermal (Ordered)
open RotationSpectrum (Magnet Wave empirical empirical_integral normal normal_char)
open MeasureTheory ProbabilityTheory
variable {P : Mat N} {u v c m L J Jz β : ℝ} {w : Magnet N} {α : ℝ → ℝ}

open Filter
open scoped Topology

abbrev PairSpace := WithLp 2 (ℝ × ℝ)

def jointLaw (f : w.Frame) (β J m : ℝ) : ProbabilityMeasure PairSpace :=
  empirical (f.prob β) (fun i => (f.prob_pos β i).le) (f.prob_sum β)
    (fun i => WithLp.toLp 2 (energy f β J m i,charge f i))

def normalPair (var a : ℝ) : ProbabilityMeasure PairSpace :=
  ⟨(((RotationSpectrum.normal (1/var) : Measure ℝ)).prod (RotationSpectrum.normal a : Measure ℝ)).map
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)), inferInstance⟩

theorem jointLaw_char (f : w.Frame) (β J m : ℝ) (z : PairSpace) :
    charFun (jointLaw f β J m : Measure PairSpace) z =
      jointChar f β J m (WithLp.ofLp z).1 (WithLp.ofLp z).2 := by
  rw [charFun_apply,jointLaw,empirical_integral,jointChar]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [WithLp.prod_inner_apply]
  simp

theorem normalPair_char {var a : ℝ} (hv : 0 < var) (ha : 0 < a) (z : PairSpace) :
    charFun (normalPair var a : Measure PairSpace) z =
      (Real.exp (-((WithLp.ofLp z).1^2)*var/2):ℂ) *
      (Real.exp (-((WithLp.ofLp z).2^2)/(2*a)):ℂ) := by
  change charFun (((RotationSpectrum.normal (1/var) : Measure ℝ).prod (RotationSpectrum.normal a : Measure ℝ)).map
    (WithLp.toLp 2)) z = _
  rw [charFun_prod,normal_char (one_div_pos.mpr hv),normal_char ha]
  congr 3
  field_simp

section Limit
variable {n : ℕ → ℕ} {T : ∀ k, Mat (n k)} {r M : ℕ → ℝ} {var : ℝ}

theorem joint_limit_by {S : ℕ → ℝ} (hj : Jz < J) (hβ : 0 < β)
    (hQ : Gaussian.Limit (fun k => system J Jz (T k)) r β (β*(J-Jz)))
    (hV : Tendsto (fun k => lengthVariance (r k*J/2) (M k)) atTop (𝓝 var)) (hv : 0 < var)
    (hK : ∀ t, Tendsto (fun k => fourierCost (r k*J/2) (r k*Jz/2) (M k) c t *
      (step (n k)*S k)) atTop (𝓝 0))
    (hB : ∀ᶠ k in atTop, ∀ t s,
      ‖jointChar (system J Jz (T k)).frame (r k) J (M k) t s -
        (gaussian (r k*J/2) (M k) t:ℂ) * Gaussian.characteristic
          (system J Jz (T k)).H (system J Jz (T k)).Q (r k) s‖ ≤
        2 * fourierCost (r k*J/2) (r k*Jz/2) (M k) c t * (step (n k)*S k)) :
    Tendsto (fun k => jointLaw (system J Jz (T k)).frame (r k) J (M k))
      atTop (𝓝 (normalPair var (β*(J-Jz)))) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro z
  have ha := mul_pos hβ (sub_pos.mpr hj)
  rw [normalPair_char hv ha]
  simp only [jointLaw_char]
  let t := (WithLp.ofLp z).1
  let s := (WithLp.ofLp z).2
  have ht := ((Real.continuous_exp.tendsto _).comp
    ((hV.const_mul (-(t^2))).div_const 2)).ofReal
  have hs := hQ.characteristic (t:=s) tendsto_const_nhds
  apply (ht.mul hs).congr_dist
  have hh := (hK t).const_mul 2
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [hB] with k hk
  rw [dist_comm,dist_eq_norm,←mul_assoc]
  exact hk t s

theorem joint_limit_of (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (T k) 0) (hg : ∀ᶠ k in atTop, Gap (T k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hb : Tendsto r atTop (𝓝 β))
    (hm : ∀ᶠ k in atTop, Ordered (r k*J/2) (M k))
    (hQ : Gaussian.Limit (fun k => system J Jz (T k)) r β (β*(J-Jz)))
    (hV : Tendsto (fun k => lengthVariance (r k*J/2) (M k)) atTop (𝓝 var)) (hv : 0 < var)
    (hK : ∀ t, Tendsto (fun k => fourierCost (r k*J/2) (r k*Jz/2) (M k) c t *
      (step (n k)*rate (T k))) atTop (𝓝 0)) :
    Tendsto (fun k => jointLaw (system J Jz (T k)).frame (r k) J (M k))
      atTop (𝓝 (normalPair var (β*(J-Jz)))) := by
  refine joint_limit_by hj hβ hQ hV hv hK ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hr,hg,hb.eventually_const_lt hβ,hm]
    with k hk h hgap hp ho
  intro t s
  exact joint_bound (system J Jz (T k)).frame h hgap hk hc hp hz hj ho t s

theorem joint_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (T k) 0) (hg : ∀ᶠ k in atTop, Gap (T k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Ordered (β*J/2) m)
    (hf : Tendsto (fun k => frob (T k) / Real.sqrt (n k)) atTop (𝓝 0)) :
    Tendsto (fun k => jointLaw (system J Jz (T k)).frame β J m)
      atTop (𝓝 (normalPair (lengthVariance (β*J/2) m) (β*(J-Jz)))) := by
  have hu : 2 < β*J/2 := (Phase.ordered_iff (Or.inl hm)).mp hm.radius
  have hQ := Gaussian.ordered hn hr hg hc hz hj hβ tendsto_const_nhds (by linarith only [hu]) hf
  refine joint_limit_of (M:=fun _ => m) hn hr hg hc hz hj hβ tendsto_const_nhds
    (Eventually.of_forall fun _ => hm) hQ tendsto_const_nhds (variance_pos hm) ?_
  intro t
  simpa only [mul_zero] using (Gaussian.rate_tendsto hn hf).const_mul
    (fourierCost (β*J/2) (β*Jz/2) m c t)

end Limit


end Squeezing.GraphEnergy.Radial
