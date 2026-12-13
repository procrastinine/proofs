module

public import Squeezing.GraphEnergySharpXXZ
public import Squeezing.DiffuseStability

@[expose] public section

/-!
# Uniform charge and radius perturbations of the finite-volume pressure

A source in the uniform axial channel may use the whole interval up to
the transverse coupling. A source in all three uniform channels changes
the supporting tangent of the scalar pressure and costs a quadratic error.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics Layer.Thermal DiffuseSpin

variable {N : ℕ} {P : Mat N} {a b c u v m w q z : ℝ}

theorem shifted_uniform (P : Mat N) (a b z : ℝ) :
    (a+b+z) • uniform N + profile P a 0 =
      a • P + (b+z) • uniform N := by
  rw [profile,zero_smul,add_zero,add_smul,add_smul,add_smul,smul_sub]
  abel

theorem shifted_stiff (hg : Gap P c) (hn : 0 < N) (ha : 0 ≤ a) (hu : a+z ≤ u)
    (hb : |b| ≤ width u c) (hz : 0 ≤ z) :
    Stiff ((a+b+z) • uniform N + profile P a 0) (u+b) (6*width u c) := by
  have hs : Stiff ((b+z) • uniform N) (b+z) (b+z) := by
    apply stiff_of_bound
    intro x
    rw [quad_scale,centeredMass]
    exact le_of_eq (by ring)
  have ht := (stiff_scaled hg hn ha (show a ≤ u-z by linarith only [hu])).add hs
  rw [show u-z+(b+z) = u+b by ring] at ht
  rw [shifted_uniform]
  apply ht.weaken hn
  have hh : width u c ≤ u*min c 1/16 := min_le_right _ _
  linarith only [hh,neg_le_abs b,hb,abs_nonneg b,
    mul_le_mul_of_nonneg_left (min_le_right c 1) hz]

theorem shifted_effect (P : Mat N) (u v b z : ℝ) :
    V ((u+b) • uniform N + profile P u 0) ((u+b) • uniform N + profile P u 0)
      ((v+b+z) • uniform N + profile P v 0) =
      MeanField.coupling P u v + (b:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • casimir N) +
        (z:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • (jz N)^2) := by
  have hx := shifted_uniform P u b 0
  rw [add_zero,add_zero] at hx
  rw [hx,shifted_uniform,MeanField.coupling,←V_uniform,HybridCasimir.z_halfSpin,
    ←component_uniform,←V_scale,←component_scale,←V_add,add_smul,←add_assoc,V,V,
    component_add Z]
  abel

theorem shifted_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 ≤ v) (hj : v+z ≤ u) (hs : Support w (u+b) q)
    (hb : |b| ≤ width u c) (hz : 0 ≤ z) :
    Capped (MeanField.coupling P u v + (b:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • casimir N) +
        (z:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • (jz N)^2))
      (N*q + multiplier u (width u c)*rate P) := by
  have hw := width_pos hu hc
  have h₀ : |(0:ℝ)| ≤ width u c := by rw [abs_zero]; exact hw.le
  have hv' : v ≤ u := by linarith only [hj,hz]
  have hx := profile_centered h hn hu.le le_rfl h₀
  have hy := profile_centered h hn hv hv' h₀
  have tx := shifted_stiff hg hn hu.le (show u+0 ≤ u by simp) hb le_rfl
  rw [add_zero] at tx
  have ty := shifted_stiff hg hn hv hj hb hz
  obtain ⟨ht,sw,hp,hm⟩ := mixed_profile h hn hu h₀
  have hr : |u+b|+|u+b|+|v+b+z| ≤ rowBound u := by
    rw [rowBound]
    linarith only [hj,hb,width_le u c,abs_add_le u b,abs_add_le v b,abs_add_le (v+b) z,
      abs_of_nonneg hv,abs_of_pos hu,abs_of_nonneg hz]
  have hh := four_capped hn (Or.inl rfl : X = X ∨ X = Y) hs hx hx hy ht
    (by unfold rowBound; linarith only [hu]) hr tx tx ty (by positivity) hp hm hw
    (width_le _ _) (by linarith)
  rw [shifted_effect,cross_scale,Complex.ofReal_zero,zero_scale_op,add_zero] at hh
  have sx := profile_size h hn hu.le le_rfl h₀
  have sy := profile_size h hn hv hv' h₀
  exact fun σ d => (hh σ d).trans
    (add_le_add (le_refl _) (remainder_le hn hu sx sx sy sw _))

variable {J Jz β : ℝ}

theorem perturbed_cap (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hj : Jz < J) (hJz : 0 ≤ Jz) (hm : Phase (β*J/2) m)
    (hb : |b| ≤ width (β*J/2) c) (hz : 0 ≤ z) (ht : z ≤ β*(J-Jz)/2) :
    Capped (((-β:ℝ):ℂ) • xxz 0 J Jz P + (b:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • casimir N) +
        (z:ℂ) • ((((N:ℝ)⁻¹:ℝ):ℂ) • (jz N)^2))
      (N*(pressure (β*J/2) m + b*m^2 + tiltCost (β*J/2)*b^2) +
        multiplier (β*J/2) (width (β*J/2) c)*rate P) := by
  have hJ := hJz.trans_lt hj
  obtain ⟨w,hw⟩ := stability hm le_rfl b
  rw [← score_eq]
  exact shifted_cap h hg hn hc (by positivity) (by positivity) (by linarith only [ht]) hw hb hz

end Squeezing.GraphEnergy.Gaussian
