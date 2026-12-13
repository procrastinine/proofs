module

public import Squeezing.RegularProfile
public import Squeezing.SpinLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-! # Spin noise for a general axial energy

For the unitary quench we bound the norm of the actual vector
(Y − g Q)ψ. The signed phase difference is essential because the
readout is along a single fixed spin direction.
-/

noncomputable section
namespace Squeezing.RegularProfile
open ChainOperators Exchange SpinBath ChargeWave Conjecture

theorem linear_phase (x : ℝ) :
    ‖phase x-phase (-x)-2*Complex.I*(x:ℂ)‖ ≤ |x|^3/3 := by
  have h (a : ℝ) : phase a = Real.cos a + (Real.sin a:ℂ)*Complex.I := by
    rw [phase,mul_comm,Complex.exp_ofReal_mul_I]
  rw [show phase x-phase (-x)-2*Complex.I*(x:ℂ) =
      2*Complex.I*(((Real.sin x - x : ℝ):ℂ)) by
    rw [h,h,Real.sin_neg,Real.cos_neg]; push_cast; ring]
  simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm (Real.sin x)]
  norm_num
  linarith only [Real.abs_sub_sin_le x]

theorem shifted_linear_phase (x a : ℝ) :
    ‖phase (-a)*(phase x-phase (-x))-2*Complex.I*(x:ℂ)‖ ≤
      |x|^3/3+2*|x| * |a| := by
  let v := 2*Complex.I*(x:ℂ)
  have he : phase (-a)*(phase x-phase (-x))-v =
      phase (-a)*(phase x-phase (-x)-v)+v*(phase (-a)-1) := by ring
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_phase,one_mul,norm_mul]
  apply add_le_add (linear_phase x)
  have hr : ‖v‖ = 2*|x| := by simp [v]
  rw [hr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [phase] using phase_lipschitz (-a) 0

variable {N : ℕ} {F : ℝ → ℝ} {b D t R g m : ℝ}

theorem phase_difference (h : RegularProfile N F b D) (hN : 0<N)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g)
    (hm : |m| ≤ N/2) :
    ‖wave F t (m-1)-wave F t (m+1) -
      wave F t m * (2*Complex.I*((2*(g/N)*m:ℝ):ℂ))‖ ≤
      2 * (R * envelope N m / N) +
      (|2*(g/N)*m|^3/3 + 2*|2*(g/N)*m| * |g/N|) := by
  let x := 2*(g/N)*m
  let u := wave F t
  let z := u m * phase (-(g/N))
  have he : u (m-1)-u (m+1)-u m*(2*Complex.I*(x:ℂ)) =
      ((u (m-1)-z*phase x)-(u (m+1)-z*phase (-x))) +
       u m*(phase (-(g/N))*(phase x-phase (-x)) - 2*Complex.I*(x:ℂ)) := by
    unfold z
    ring
  rw [he]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [two_mul]
    exact (norm_sub_le ..).trans <| add_le_add (h.other_step hN ht hR hT hg hm)
        (h.one_step hN ht hR hT hg hm)
  · rw [norm_mul,show ‖u m‖=1 from wave_norm ..,one_mul]
    exact shifted_linear_phase ..

theorem bound_residual (hN : 0<N) (hg : 0≤g) (hc : g^3 ≤ N) (hR : 0≤R) (m : ℝ) :
    (N:ℝ)/4 * (2*(R*envelope N m/N) +
        (|2*(g/N)*m|^3/3 + 2*|2*(g/N)*m| * |g/N|)) + |m| ≤
         (3+R)*envelope N m := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hs : g^2 ≤ N := by
    rcases le_total g 1 with h|h
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg g)]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*(g/N) by positivity),
    abs_of_nonneg (show 0 ≤ g/N by positivity)]
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (pow_nonneg (abs_nonneg m) 3)) (sq_nonneg (N:ℝ))
  have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (abs_nonneg m)) hp.le
  rw [show (N:ℝ)*|m|^3/(N:ℝ)^2 = |m|^3/N by field_simp] at h1
  rw [show (N:ℝ)*|m|/(N:ℝ) = |m| by field_simp] at h2
  calc
    _ = R*envelope N m/2 + (2/3)*(g^3*|m|^3/(N:ℝ)^2) +
        g^2*|m|/N + |m| := by field_simp; ring
    _ ≤ _ := by
      have he : 0 ≤ R*envelope N m := mul_nonneg hR (envelope_pos ..).le
      have hm := charge_le N m
      have hc' : |m|^3/N ≤ envelope N m := by unfold envelope; linarith [abs_nonneg m]
      linarith only [h1,h2,hm,hc',he,envelope_pos N m]

theorem pointwise (h : RegularProfile N F b D) (hN : 0<N)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g)
    (hc : g^3 ≤ N) (hm : |m| ≤ N/2) :
    ‖y N (wave F t) m - (g:ℂ)*((m:ℂ)*wave F t m)‖ ≤ (3+R)*envelope N m := by
  have hp : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let u := wave F t
  let B := (m:ℂ)/2*(u (m-1)+u (m+1))
  have hb : ‖B‖ ≤ |m| := by
    have hh := norm_add_le (u (m-1)) (u (m+1))
    have hu : ∀ l, ‖u l‖ = 1 := wave_norm F t
    rw [hu,hu] at hh
    dsimp only [B]
    rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg m)]
  let d := 2*Complex.I*((2*(g/N)*m:ℝ):ℂ)
  have h0 : -Complex.I*((N:ℂ)/4*(u m*d)) = (g:ℂ)*((m:ℂ)*u m) := by
    unfold d
    push_cast
    field_simp
    ring_nf
    norm_num [Complex.I_sq]
  have he : y N u m - (g:ℂ)*((m:ℂ)*u m) =
      -Complex.I * ((N:ℂ)/4 * (u (m-1) - u (m+1) - u m*d) + B) := by
    rw [←h0]
    unfold y B
    ring
  rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul]
  refine (norm_add_le ..).trans <| le_trans ?_
    (bound_residual hN (show 0≤g by rw [←hg]; exact mul_nonneg h.nonneg ht) hc hR m)
  apply add_le_add _ hb
  rw [norm_mul,show ‖(N:ℂ)/4‖ = (N:ℝ)/4 by simp]
  exact mul_le_mul_of_nonneg_left (h.phase_difference hN ht hR hT hg hm) (by positivity)

theorem residual (h : RegularProfile N F b D) (hN : 0<N)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g)
    (hc : g^3 ≤ N) :
    ‖transverse N 1 (-g) (state N (wave F t))‖^2 ≤ 6*(3+R)^2*N := by
  rw [transverse_state]
  apply sector_norm hN
  intro m hm
  simpa only [ChargeWave.read,Complex.ofReal_one,one_mul,Complex.ofReal_neg,neg_mul,sub_eq_add_neg]
    using h.pointwise hN ht hR hT hg hc hm

theorem transverse_noise (h : RegularProfile N F b D) (hN : 0<N)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g)
    (hc : g^3 ≤ N) :
    ‖jy N (state N (wave F t))‖^2 ≤ 6*(3+R+g)^2*N := by
  rw [y_state]
  apply sector_norm hN
  intro m hm
  have hg' : 0 ≤ g := hg ▸ mul_nonneg h.nonneg ht
  rw [add_mul]
  refine (norm_le_norm_sub_add _ ((g:ℂ)*((m:ℂ)*wave F t m))).trans
    (add_le_add (h.pointwise hN ht hR hT hg hc hm) ?_)
  rw [norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hg']
  exact mul_le_mul_of_nonneg_left (charge_le N m) hg'

theorem obstruction (h : RegularProfile N F b D) (hN : 0<N)
    (ht : 0≤t) (hR : 0≤R) (hT : D*t ≤ R*N) (hg : b*t=g)
    (hc : g^3 ≤ N) {q : ℝ} (hw : squeezeWitness (state N (wave F t)) q) :
    1 ≤ q*(1+24*(3+R+g)^2) := by
  obtain ⟨v,w,hu,hv,hw',_⟩ := SpinLimit.axis (wave_norm F t) (h.symmetry t) hw
  have hq := (sq_nonneg _).trans hv
  have hn : 0 < (N:ℝ) := by positivity
  have hy := h.transverse_noise hN ht hR hT hg hc
  have hw'' : w^2 ≤ 24*q*(3+R+g)^2 := by
    apply (mul_le_mul_iff_of_pos_left hn).mp
    linarith only [hw',mul_le_mul_of_nonneg_left hy (show 0 ≤ 4*q by positivity)]
  linarith only [hu,hv,hw'']

end Squeezing.RegularProfile
