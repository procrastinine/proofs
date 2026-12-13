module

public import Squeezing.GraphEnergyGaussianRadial

@[expose] public section

/-!
# Nonasymptotic concentration of the total spin

Testing the Gibbs variational principle after a smooth measurement yields
a mean square bound without first passing to macroscopic spectral cuts.
The affine scores recover the square of the centered Casimir while the
quadratic response of the pressure pays for recording the outcome.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics GraphSpin Layer.Thermal DiffuseSpin
variable {N : ℕ} {G U ρ : Op N} {P : Mat N} {u v m c t q : ℝ}

def price (t : ℝ) := 2 + Real.log 4 - Real.log (t/2) / 2

theorem line_preserve (r : Readout U) :
    compress r.P (fun n => line U n.val) =
      U*U - compress r.P (fun n => deviation U n.val) := by
  have hp : compress r.P (fun _ => U*U) = U*U := by
    refine r.preserve (T:=U*U) (f:=fun i => r.e i*r.e i) ?_
    intro i
    rw [mul_apply_eq_comp,r.eigen,map_smul,r.eigen,smul_smul,Complex.ofReal_mul]
  simp only [Sharp.deviation,compress_sub,hp,sub_sub_cancel]

theorem line_symmetric (hg : G.toLinearMap.IsSymmetric) (h : U.toLinearMap.IsSymmetric)
    (x t : ℝ) : (G + (t:ℂ) • line U x).toLinearMap.IsSymmetric := by
  have ht := scalar_symmetric (line_symm h x) t
  exact LinearMap.IsSymmetric.add hg ht

theorem line_cap_compress (r : Readout U) (hg : G.toLinearMap.IsSymmetric)
    (ht : 0 < t) (ht' : t ≤ 1)
    (h : ∀ n : r.record, Capped (G + (t:ℂ) • line U n.val) (q + -(t/2)*(n.val:ℝ)^2)) :
    Capped (compress r.P (fun n => G + (t:ℂ) • line U n.val)) (q + price t) := by
  have ht'': ∀ n : r.record, (G + (t:ℂ) • line U (n.val:ℝ)).toLinearMap.IsSymmetric :=
    fun n => line_symmetric hg r.symmetric n.val t
  let B (n : r.record) := G + (t:ℂ) • line U (n.val:ℝ)
  let C (n : r.record) := q + -(t/2)*(n.val:ℝ)^2
  have hT : ∀ n, (B n).toLinearMap.IsSymmetric := ht''
  have hC : ∀ n, Capped (B n) (C n) := h
  have hs : ∑ n, Real.exp (C n) ≤ Real.exp (q + price t) := by
    unfold C
    simp only [Real.exp_add,←Finset.mul_sum]
    rw [←Finset.sum_subtype r.record (fun _ => Iff.rfl)
      (fun n => Real.exp (-(t/2)*(n:ℝ)^2))]
    exact mul_le_mul_of_nonneg_left (normalizer r.record (half_pos ht)
      (by linarith only [ht'])) (Real.exp_pos _).le
  exact Measurement.capped (T:=B) (q:=C) (r:=q+price t) r.complete hT hC hs

theorem line_bound (r : Readout U) (hg : G.toLinearMap.IsSymmetric) (d : Density ρ)
    (ht : 0 < t) (ht' : t ≤ 1)
    (h : ∀ n : r.record, Capped (G + (t:ℂ) • line U n.val) (q + -(t/2)*(n.val:ℝ)^2)) :
    d.entropy + mean ρ (Sharp.channel r.P G) + t*mean ρ (U^2) ≤ q + price t + t := by
  have hh := line_cap_compress r hg ht ht' h ρ d
  rw [compress_add,compress_scale,line_preserve,mean_add,mean_scale,mean_sub] at hh
  rw [Sharp.channel,sq]
  linarith only [hh,mul_le_mul_of_nonneg_left (r.error d) ht.le]

def sensitivity (u c : ℝ) := min (width u c / 4) (1/(8*tiltCost u))

theorem sensitivity_pos (hu : 0 < u) (hc : 0 < c) : 0 < sensitivity u c := by
  have hw := width_pos hu hc
  have ht := tiltCost_pos u
  unfold sensitivity
  positivity

theorem sensitivity_le (u c : ℝ) : sensitivity u c ≤ 1 :=
  (min_le_left _ _).trans (by linarith only [width_le u c])

theorem centered_response (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hm : Phase u m) (hv : 0 ≤ v) (hj : v ≤ u) {b : ℝ} (hb : |b| ≤ width u c) :
    Capped (MeanField.coupling P u v + ((b/N:ℝ):ℂ) • spinError N m)
      (N*pressure u m + multiplier u (width u c)*rate P + N*tiltCost u*b^2) := by
  obtain ⟨w,hw⟩ := stability hm le_rfl b
  have hh := shifted_cap h hg hn hc hm.positive hv
    (show v+0 ≤ u by simpa only [add_zero] using hj) hw hb le_rfl
  intro σ d
  have hs := hh σ d
  rw [Complex.ofReal_zero,zero_scale_op,add_zero,mean_add,mean_scale,mean_scale] at hs
  rw [mean_add,mean_scale,spinError,mean_sub,mean_scale,mean_one d.trace,mul_one,mul_sub,
    show b/N*((N:ℝ)^2*m^2) = N*b*m^2 by field_simp,div_eq_mul_inv]
  linarith only [hs]

theorem line_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hm : Phase u m) (hv : 0 ≤ v) (hj : v ≤ u) (a : ℝ) (ha : step N * |a| ≤ 2) :
    Capped (MeanField.coupling P u v + (sensitivity u c:ℂ) • line (radial N m) a)
      (N*pressure u m + multiplier u (width u c)*rate P + -(sensitivity u c/2)*a^2) := by
  let t := sensitivity u c
  have ht : 0 < t := sensitivity_pos hm.positive hc
  have hu : t ≤ width u c / 4 := min_le_left _ _
  have hs : t ≤ 1/(8*tiltCost u) := min_le_right _ _
  have hx : |2*t*a*step N| ≤ width u c := by
    rw [abs_mul,abs_mul,abs_of_pos (step_pos hn),abs_of_pos (by positivity : 0 < 2*t)]
    linarith only [mul_le_mul_of_nonneg_left ha ht.le,hu]
  have hk : N*tiltCost u*(2*t*a*step N)^2 ≤ t/2*a^2 := by
    have ht' := tiltCost_pos u
    have hl := (le_div_iff₀ (by positivity)).mp hs
    rw [mul_pow,show (N:ℝ)*tiltCost u*((2*t*a)^2*step N^2) =
      N*step N^2*tiltCost u*(2*t*a)^2 by ring,step_normal hn]
    linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ t*a^2)]
  intro σ d
  have he := centered_response h hg hn hc hm hv hj hx σ d
  rw [mean_add,mean_scale] at he
  rw [mean_add,mean_scale,line_mean d,radial,mean_scale]
  change _ + (_ + t * _) ≤ _ + -(t/2)*a^2
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he,hk]

def radialCost (u v c : ℝ) :=
  (multiplier u (width u c) + |price (sensitivity u c)| + 1 + 640*localNorm u v) /
    sensitivity u c

theorem concentration (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hm : Phase u m) (hv : 0 ≤ v) (hj : v ≤ u) (d : Density ρ)
    (hd : N*pressure u m ≤ d.entropy + mean ρ (MeanField.coupling P u v)) :
    mean ρ ((radial N m)^2) ≤ radialCost u v c * rate P := by
  obtain ⟨B,E,hE⟩ := eigenbasis _ (radial_symm N m)
  let r : Readout (radial N m) := ⟨B,E,hE,radial_symm N m⟩
  have ht := sensitivity_pos hm.positive hc
  have hy := sensitivity_le u c
  have he := line_bound (G:=MeanField.coupling P u v) r (V_symmetric _ _ _) d ht hy
    (fun n => line_cap h hg hn hc hm hv hj n.val
      (record_bound r hn hm.bounds.1 hm.bounds.2 n))
  have ha := disturbance (G:=MeanField.coupling P u v) r hn (V_band _ _ _)
    (coupling_bound h le_rfl u v) d
  have hb : 0 ≤ |price (sensitivity u c)| + 1 + 640*localNorm u v := by
    unfold localNorm
    positivity
  rw [radialCost,div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith only [hd,he,ha,hy,le_abs_self (price (sensitivity u c)),
    mul_le_mul_of_nonneg_left (rate_one hn P) hb]

variable {J Jz β : ℝ}

theorem gibbs_concentration (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) :
    mean (base (xxz 0 J Jz P) β) ((radial N m)^2) ≤
      radialCost (β*J/2) (β*Jz/2) c * rate P := by
  refine concentration h hg hn hc hm (by positivity) (by gcongr)
    (gibbs_density (ferro_symm J Jz P) β) ?_
  rw [←pressure_id]
  exact MeanField.pressure_lower h hm Jz

end Squeezing.GraphEnergy.Gaussian
