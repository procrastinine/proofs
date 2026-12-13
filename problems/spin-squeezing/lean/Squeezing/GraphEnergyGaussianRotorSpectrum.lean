module

public import Squeezing.GraphEnergyGaussianRotorRadius
public import Squeezing.GraphEnergyGaussianRotorLaw

@[expose] public section

/-!
# A thermal equation of motion controls the transition spectrum

The norm of the commutator error is exactly a weighted mean square
distance from a line. With a varying temperature its slope in the
limiting units changes by a vanishing amount. The susceptibility
bound and the norm of the measured observable control this change.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology
variable {N : ℕ} {w : Magnet N} {β a r ε C : ℝ}

theorem drift_entry (f : w.Frame) (a : ℝ) (i j : f.ι) :
    f.entry (driftError w a) i j =
      ((f.E j-f.E i-a/N*f.charge i:ℝ):ℂ) * f.entry w.A i j := by
  have ht : f.entry (w.A*bias w a) i j =
      ((a/N*f.charge i:ℝ):ℂ) * f.entry w.A i j := by
    change ⟪f.B j,w.A (((a/N:ℝ):ℂ) • w.Q (f.B i))⟫_ℂ = _
    rw [f.hq,smul_smul,map_smul,inner_smul_right,Complex.ofReal_mul]
    rfl
  rw [driftError,show f.entry (w.D - w.A*bias w a) i j =
    f.entry w.D i j - f.entry (w.A*bias w a) i j from inner_sub_right _ _ _,
    f.velocity,ht,Complex.ofReal_sub (f.E j-f.E i),sub_mul]

def displacement (s : Law) (u : ℝ) := s.avg (fun i => (s.gap i-u*s.charge i)^2)

theorem unit_slope (s : Law) (u : ℝ) :
    s.mismatch ≤ 2*displacement s u + 2*(u-1)^2*s.axial := by
  rw [displacement,Law.axial,←Law.avg_mul,←Law.avg_mul,←Law.avg_add]
  apply s.avg_mono
  intro i
  linarith only [sq_nonneg (s.gap i-u*s.charge i-(u-1)*s.charge i)]

theorem displacement_eq (f : w.Frame) (hβ : 0 < β) (hr : 0 < r)
    (he : 0 < ε) (heq : ε^2 = (N:ℝ)⁻¹) (a : ℝ) :
    displacement (f.data hβ hr he).law (β*a/r) =
      r*(β/r)^2*(prepared (base w.H β) (driftError w a)/ε)^2 := by
  have d := gibbs_density w.hH β
  rw [displacement,Gibbs.average,div_pow (prepared _ _),prepared_sq d.positive,base_mean w.hH,
    f.forward,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun (i : f.ι) _ => ?_
  rw [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun (j : f.ι) _ => ?_
  change r*f.prob β i*‖f.entry w.A i j‖^2 *
    (β/(r*ε)*(f.E j-f.E i)-β*a/r*(ε*f.charge i))^2 = _
  rw [drift_entry,norm_mul,mul_pow (‖_‖),Complex.norm_real,Real.norm_eq_abs,sq_abs,
    div_eq_mul_inv a,←heq]
  field_simp

theorem row_bound (f : w.Frame) (hβ : 0 < β) (hr : 0 < r)
    (he : 0 < ε) (hc : ‖w.A‖ ≤ C) (i : f.ι) :
    (f.data hβ hr he).row i ≤ 1+C^2 := by
  rw [f.row,Magnet.expval_sq]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (w.A.le_opNorm _).trans
  rwa [f.B.norm_eq_one,mul_one]

variable {n : ℕ → ℕ} {W : ∀ k, Magnet (n k)} {d : Scale} {b : ℕ → ℝ}

theorem mismatch_limit (F : ∀ k, (W k).Frame)
    (hr : 0 < r) (hp : ∀ k, 0 < b k) (hb : Tendsto b atTop (𝓝 β))
    (hd : ∀ᶠ k in atTop, d.step k^2 = (n k:ℝ)⁻¹) (ha : r = β*a)
    (hc : ∀ᶠ k in atTop, ‖(W k).A‖ ≤ C)
    (h : Ordered d (fun k => (F k).data (hp k) hr (d.pos k)))
    (he : Tendsto (fun k => prepared (base (W k).H (b k)) (driftError (W k) a) /
      d.step k) atTop (𝓝 0)) :
    Tendsto (fun k => ((F k).data (hp k) hr (d.pos k)).law.mismatch) atTop (𝓝 0) := by
  let g := fun k => (F k).data (hp k) hr (d.pos k)
  have hs := (((hb.mul_const a).div_const r).sub_const 1).pow 2
  rw [←ha,div_self hr.ne',sub_self,zero_pow (by decide : 2 ≠ 0)] at hs
  have ht := ((((hb.div_const r).pow 2).const_mul r).mul (he.pow 2)).const_mul 2
  have hu := ht.add (((hs.const_mul 2).mul (h.variance.const_mul (C^2))))
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] at hu
  apply squeeze_zero' (Eventually.of_forall fun _ => Law.mismatch_nonneg _) _ hu
  filter_upwards [hd,hc] with k hk hC
  apply (unit_slope (g k).law (b k*a/r)).trans
  rw [show displacement (g k).law (b k*a/r) = _ from
      displacement_eq (F k) (hp k) hr (d.pos k) hk a]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ((F k).axial (hp k) hr (d.pos k)).trans
  have hp' : 0 ≤ (g k).moment :=
    Finset.sum_nonneg fun i _ => mul_nonneg ((g k).prob i) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hC 2)
    (mul_nonneg hr.le hp')

theorem power_limit (F : ∀ k, (W k).Frame)
    (hr : 0 < r) (hp : ∀ k, 0 < b k) (hb : Tendsto b atTop (𝓝 β))
    (hd : ∀ᶠ k in atTop, d.step k^2 = (n k:ℝ)⁻¹) (ha : r = β*a)
    (hc : ∀ᶠ k in atTop, ‖(W k).A‖ ≤ C)
    (h : Ordered d (fun k => (F k).data (hp k) hr (d.pos k)))
    (he : Tendsto (fun k => prepared (base (W k).H (b k)) (driftError (W k) a) /
      d.step k) atTop (𝓝 0)) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hu' : ∀ᶠ k in atTop, 0 ≤ u k) :
    Tendsto (fun k => ((F k).data (hp k) hr (d.pos k)).law.power (u k))
      atTop (𝓝 1) :=
  h.power_of_mismatch (mismatch_limit F hr hp hb hd ha hc h he)
    (le_add_of_nonneg_right (sq_nonneg C)) (hc.mono fun k hk =>
      row_bound (F k) (hp k) hr (d.pos k) hk) hu hu'

end Squeezing.GraphEnergy.Gaussian
