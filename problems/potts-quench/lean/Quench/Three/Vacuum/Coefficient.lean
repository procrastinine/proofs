module

public import Quench.Potts.ArcGridLimit
public import Quench.Three.Vacuum.Wave

/-!
# Angular harmonics of the vacuum cylinder

The finite Fourier projection is exact for every circumference.
Convergence at moving angular points allows passage from the
discrete average to the cosine coefficient of the limiting cylinder.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular MeasureTheory

variable {M : ℕ} [NeZero M]

theorem vacuum_harmonic_average (S : RowSpectrum Colour M) (f : Colour → ℝ)
    (k : ℤ) (t : ℕ) (A : ℝ) :
    (M:ℂ)⁻¹ * ∑ j : Fin M, harmonic k (Arc.node M j.val) *
      (vacuumWave S f t j.val / (A:ℂ)) = ↑(vacuumMode S f k t / A) := by
  have hn : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp only [Arc.node,vacuumWave,← mul_div_assoc,← Finset.sum_div,Complex.ofReal_div]
  congr 1
  simp only [Finset.mul_sum,vacuumMode,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  let x : ℂ := ↑((S.line b).square (ringVacuum Colour M) ell ^ t * ‖S.spin f i b‖^2)
  have hx (j : Fin M) : (M:ℂ)⁻¹ * (harmonic k (j.val / (M:ℝ)) *
      (x * star (S.ratio i b ^ j.val))) = (M:ℂ)⁻¹ * x *
        (harmonic k (1/(M:ℝ)) ^ j.val * star (S.ratio i b ^ j.val)) := by
    rw [harmonic_power,mul_one_div]
    ring
  change (∑ j : Fin M, (M:ℂ)⁻¹ * (harmonic k (j.val / (M:ℝ)) *
    (x * star (S.ratio i b ^ j.val)))) = _
  simp only [hx]
  rw [← Finset.mul_sum,S.ratio_sum i b (harmonic_period k M)]
  split
  · unfold x
    field_simp
  simp

theorem harmonic_re (k : ℤ) (τ : ℝ) :
    (harmonic k τ).re = cos (k.natAbs * (2*π*τ)) := by
  rw [harmonic,show -(2*π:ℂ)*Complex.I*k*τ = ↑(-((k:ℝ)*(2*π*τ)))*Complex.I by
    push_cast;ring,Complex.exp_ofReal_mul_I_re,cos_neg]
  rcases k with n|n
  · simp
  · simp
    rw [show (-(1:ℝ) + -(n:ℝ))*(2*π*τ) = -(((n:ℝ)+1)*(2*π*τ)) by ring,Real.cos_neg]

def angularPair (x r B : ℝ) (k : ℤ) (τ : ℝ) :=
  harmonic k τ * ↑(B * Thermal.cylinder x r (2*π*τ))

theorem angularPair_continuous (x : ℝ) {r : ℝ} (hr : 0 < r) (B : ℝ) (k : ℤ) :
    Continuous (angularPair x r B k) :=
  (harmonic_continuous k).mul (Complex.continuous_ofReal.comp
    (continuous_const.mul ((Thermal.cylinder_continuous x hr).comp (by fun_prop))))

theorem angularPair_integral (x : ℝ) {r : ℝ} (hr : 0 < r) (B : ℝ) (k : ℤ) :
    (∫ τ in (0:ℝ)..1, angularPair x r B k τ).re =
      B / (2*π) * Thermal.coefficient (Thermal.cylinder x r) k.natAbs := by
  have he := integral_re ((angularPair_continuous x hr B k).intervalIntegrable
    (μ := volume) 0 1).1
  simp only [RCLike.re_to_complex] at he
  let F := fun θ => Thermal.cylinder x r θ * cos (k.natAbs * θ)
  have ht := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) F
    (show 2*π ≠ 0 by positivity)
  rw [mul_zero,mul_one,smul_eq_mul,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by positivity)] at ht
  rw [intervalIntegral.integral_of_le zero_le_one,← he]
  refine Eq.trans (b := B * ∫ τ in Set.Ioc (0:ℝ) 1, F (2*π*τ)) ?_ ?_
  · rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun τ => ?_
    simp only [angularPair,F,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      harmonic_re,mul_zero,sub_zero]
    ring
  rw [ht,Thermal.coefficient,Thermal.circle,div_eq_mul_inv,mul_assoc]

variable {ι : Type*} {l : Filter ι} {n t : ι → ℕ} [∀ i, NeZero (n i)]
  {S : ∀ i, RowSpectrum Colour (n i)} {A : ι → ℝ} {f : Colour → ℝ}
  {r u : ℝ} {W : ℕ → Weights}

theorem HasTable.coefficient_limit (h : HasTable l S f A (W 0)) (hw : Control W u)
    (hu : 0 ≤ u) (hu' : u < 8/3) (hn : Tendsto n l atTop)
    (ho : ∀ i, (S i).Orthonormal) (hA : ∀ᶠ i in l, 0 < A i)
    (ha : AxisBound l normalization f n A)
    (ht : Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 (r/(2*π)))) (hr : 0 < r) (k : ℤ) :
    Tendsto (fun i => vacuumMode (S i) f k (t i) / A i) l
      (𝓝 (W 0 (origin,⟨2,0,0⟩) / (2*π) *
        Thermal.coefficient (Thermal.cylinder (2/15) r) k.natAbs)) := by
  let G := fun i (a : Fin (n i)) => harmonic k (Arc.node (n i) a.val) *
    (vacuumWave (S i) f (t i) a.val / (A i:ℂ))
  have hg := Arc.node_limit (G := G) hn
    (angularPair_continuous (2/15) hr (W 0 (origin,⟨2,0,0⟩)) k)
  rw [← angularPair_integral _ hr]
  refine ((Complex.continuous_re.tendsto _).comp (hg ?_)).congr fun i => ?_
  swap
  · simp only [Function.comp_apply,G,vacuum_harmonic_average,Complex.ofReal_re]
  intro v hv z x hz
  have hs : Tendsto (fun i => ((z i).val:ℝ)/n i) v (𝓝 (2*π*x/(2*π))) := by
    rw [mul_div_cancel_left₀ _ (by positivity)]
    exact hz
  have h' : HasTable v S f A (W 0) := fun p => (h p).mono_left hv
  have ha' : AxisBound v normalization f n A := by
    intro b B hb hB
    obtain ⟨C,hC,hc⟩ := ha b B hb hB
    exact ⟨C,hC,hc.filter_mono hv⟩
  exact (((harmonic_continuous k).tendsto _).comp hz).mul
    (h'.wave_limit hw hu hu' (hn.mono_left hv) ho (hA.filter_mono hv) ha'
      (ht.mono_left hv) hr hs)

end Quench.Potts.Three.Magnetic
