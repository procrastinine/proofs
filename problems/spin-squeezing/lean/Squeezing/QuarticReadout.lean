module

public import Squeezing.QuarticFloor
public import Squeezing.ProfileRate

@[expose] public section

/-!
# Cancelling the cubic error of a spin measurement

We write N = r^5. A useful quartic phase has linear half-difference
m/r³ and cubic coefficient close to 1/(6 r⁹). The mismatch allowed
here is large enough to accommodate an integer number of revolutions
of the quadratic term.
-/

noncomputable section
namespace Squeezing.QuarticReadout
open ChainOperators Conjecture GuardHilbert ChargeWave Exchange SpinBath

def energy (r d m : ℝ) := m^2/(2*r^3)+d*m^4/r^10
def angle (r d m : ℝ) := m/r^3+4*d*(m^3+m)/r^10
def shift (r d m : ℝ) := 1/(2*r^3)+d*(6*m^2+1)/r^10

theorem adjacents (r d m : ℝ) :
    wave (energy r d) 1 (m-1) =
      wave (energy r d) 1 m * phase (-shift r d m) * phase (angle r d m) ∧
    wave (energy r d) 1 (m+1) =
      wave (energy r d) 1 m * phase (-shift r d m) * phase (-angle r d m) := by
  unfold wave
  constructor <;> rw [←phase_add,←phase_add] <;> congr 1 <;>
    unfold energy shift angle <;> ring

theorem measurement (N : ℕ) (r d m : ℝ) :
    y N (wave (energy r d) 1) m = wave (energy r d) 1 m * phase (-shift r d m) *
      ((N:ℂ)/2 * (Real.sin (angle r d m):ℂ) -
        Complex.I * (m:ℂ) * (Real.cos (angle r d m):ℂ)) := by
  have h (a : ℝ) : phase a = Real.cos a + (Real.sin a:ℂ)*Complex.I := by
    rw [phase,mul_comm,Complex.exp_ofReal_mul_I]
  rw [y,(adjacents r d m).1,(adjacents r d m).2,h (angle r d m),h (-angle r d m),
    Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring_nf
  norm_num [Complex.I_sq]

variable {N : ℕ} {r d : ℝ}

theorem sine_error (hr : 1 ≤ r) (hd : 0 ≤ d) (hd' : d ≤ r) (hc : |d-r/24| ≤ 7)
    (m : ℝ) :
    |Real.sin (angle r d m)-m/r^3| ≤
      64*|m|^5/r^15 + 28*|m|^3/r^10 + 4*|m|/r^9 := by
  have hp : 0 < r := by linarith
  let x := m/r^3
  have he : angle r d m - (x+x^3/6) = 4*(d-r/24)*m^3/r^10 + 4*d*m/r^10 := by
    unfold x angle; field_simp; ring
  have hh := Real.abs_sin_sub_sin_le (angle r d m) (x+x^3/6)
  rw [he] at hh
  have h1 : |4*(d-r/24)*m^3/r^10| ≤ 28*|m|^3/r^10 := by
    rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (by positivity : (0:ℝ)<r^10),
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg (abs_nonneg m) 3)]
  have h2 : |4*d*m/r^10| ≤ 4*|m|/r^9 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hd,abs_of_pos (by positivity : (0:ℝ)<r^10),
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hd' (abs_nonneg m)]
  have hu := (abs_add_le _ _).trans (add_le_add h1 h2)
  have h0 := FifthOrder.correction x
  rw [show 64*|x|^5 = 64*|m|^5/r^15 by
    unfold x; rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<r^3)]; ring] at h0
  apply (abs_sub_le _ (Real.sin (x+x^3/6)) _).trans
  linarith only [h0,hh,hu]

theorem shift_error (hr : 1 ≤ r) (hd : 0 ≤ d) (hd' : d ≤ r) (m : ℝ) :
    |shift r d m| * |m/r^3| ≤ 2*|m|/r^5 + 6*|m|^3/r^10 := by
  have hp : 0 < r := by linarith
  have h : shift r d m ≤ 1/(2*r^3) + r*(6*m^2+1)/r^10 :=
    add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd' (by positivity)) (by positivity))
  rw [abs_of_nonneg (show 0 ≤ shift r d m by unfold shift; positivity),abs_div,
    abs_of_pos (by positivity : 0<r^3)]
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  rw [←sq_abs m]
  field_simp
  have h0 := abs_nonneg m
  have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ hr (n:=2)) (pow_nonneg h0 3)
  have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ hr (n:=7)) h0
  have h3 := mul_le_mul_of_nonneg_right hr (mul_nonneg h0 (pow_nonneg hp.le 6))
  linarith only [h1,h2,h3,h0]

theorem sine_vector (x s h : ℝ) :
    ‖phase (-h)*(Real.sin s:ℂ)-(x:ℂ)‖ ≤ |Real.sin s-x| + |h| * |x| := by
  rw [show phase (-h)*(Real.sin s:ℂ)-(x:ℂ) =
    phase (-h)*((Real.sin s-x:ℝ):ℂ)+(phase (-h)-1)*(x:ℂ) by push_cast; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_phase,one_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_right _ (by positivity))
  simpa only [phase,Real.norm_eq_abs,abs_neg] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=-h))

theorem vector_error (N : ℕ) (u : ℂ) (hu : ‖u‖=1) (x s h m : ℝ) :
    ‖u*phase (-h)*((N:ℂ)/2 * (Real.sin s:ℂ) - Complex.I*(m:ℂ)*(Real.cos s:ℂ))
        - (N:ℂ)/2*(x:ℂ)*u‖ ≤
    (N:ℝ)/2*(|Real.sin s-x|+|h| * |x|) + |m| := by
  have he : u*phase (-h)*((N:ℂ)/2 * (Real.sin s:ℂ) - Complex.I*(m:ℂ)*(Real.cos s:ℂ))
        - (N:ℂ)/2*(x:ℂ)*u =
    u*((N:ℂ)/2*(phase (-h)*(Real.sin s:ℂ)-(x:ℂ)) -
      phase (-h)*Complex.I*(m:ℂ)*(Real.cos s:ℂ)) := by ring
  rw [he,norm_mul,hu,one_mul]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · rw [norm_mul,show ‖(N:ℂ)/2‖ = (N:ℝ)/2 by simp]
    exact mul_le_mul_of_nonneg_left (sine_vector x s h) (by positivity)
  · rw [norm_mul,norm_mul,norm_mul,norm_phase,Complex.norm_I,one_mul,one_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem pointwise (hr : 1 ≤ r) (hn : r^5=N)
    (hd : 0 ≤ d) (hd' : d ≤ r) (hc : |d-r/24| ≤ 7) (m : ℝ) :
    ‖ChargeWave.read N (wave (energy r d) 1) 1 (-(r^2/2)) m‖ ≤
      32*(envelope N m + |m|^5/(N:ℝ)^2) := by
  have hp : 0 < r := by linarith
  have he : ((r^2/2:ℝ):ℂ)*(m:ℂ) = (N:ℂ)/2*((m/r^3:ℝ):ℂ) := by
    rw [←Complex.ofReal_natCast,←hn]
    push_cast
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  rw [ChargeWave.read,Complex.ofReal_one,one_mul,measurement,Complex.ofReal_neg,
    neg_mul,←sub_eq_add_neg,←mul_assoc ((r^2/2:ℝ):ℂ),he]
  apply (vector_error _ _ (RegularProfile.wave_norm ..) (m/r^3) _ _ _).trans
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (sine_error hr hd hd' hc m) (shift_error hr hd hd' m))
      (by positivity : (0:ℝ) ≤ N/2)) le_rfl)
  have hh : r^5* (4*|m|/r^9) ≤ 4*|m| := by
    field_simp
    exact le_mul_of_one_le_left (abs_nonneg m) (one_le_pow₀ hr)
  unfold envelope
  rw [←hn]
  have ha : 0 ≤ |m|^3/r^5 := by positivity
  calc
    _ = 32*(|m|^5/(r^5)^2) + 17*(|m|^3/r^5) + 2*|m| + r^5*(4*|m|/r^9)/2 := by
      field_simp
      ring
    _ ≤ _ := by linarith only [ha,abs_nonneg m,hh]

theorem residual (hN : 0 < N) (hr : 1 ≤ r) (hn : r^5=N)
    (hd : 0 ≤ d) (hd' : d ≤ r) (hc : |d-r/24| ≤ 7) :
    ‖transverse N 1 (-(r^2/2)) (state N (wave (energy r d) 1))‖^2 ≤ 14336*N := by
  let y := ChargeWave.read N (wave (energy r d) 1) 1 (-(r^2/2))
  have hy (m : ℝ) :
      ‖y m‖^2 ≤ 2048 * (envelope N m ^ 2 + m^10/(N:ℝ)^4) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (pointwise hr hn hd hd' hc m) 2
    apply h.trans
    have hh : (|m|^5/(N:ℝ)^2)^2 = m^10/(N:ℝ)^4 := by
      rw [div_pow,←pow_mul,←pow_mul,show (5:ℕ)*2=2*5 by decide,pow_mul,sq_abs]
      ring
    rw [←hh]
    linarith only [sq_nonneg (envelope N m - |m|^5/(N:ℝ)^2)]
  have hm : (∑ x : Config N, (bathCharge x/2)^10)/(2:ℝ)^N ≤
      945/1024 * (N:ℝ)^5 := by
    have h := BinomialMoment.even hN 5
    norm_num [BinomialMoment.C] at h
    exact h
  have hp : (0:ℝ) < 2^N := by positivity
  have hm' : (∑ x : Config N, (bathCharge x / 2)^10)/(N:ℝ)^4 ≤ (N:ℝ)*2^N := by
    rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)^4)]
    linarith only [(div_le_iff₀ hp).mp hm,show 0≤(N:ℝ)^5*2^N by positivity]
  rw [transverse_state,ChargeWave.norm_sq,div_le_iff₀ hp]
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ)
    (fun x : Config N => fun _ => hy (bathCharge x/2)))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_div]
  linarith only [envelope_sum hN,hm']

theorem regular (hN : 0<N) (hr : 1 ≤ r) (hn : r^5=N)
    (hd : 0 ≤ d) (hd' : d ≤ r) :
    RegularProfile N (energy r d) (r^2/2) (15*(r*N)) := by
  have hp : 0 < r := by linarith
  apply AxialBand.regular
  refine ⟨by positivity, one_le_mul_of_one_le_of_one_le hr (by exact_mod_cast hN),
    fun m => by unfold energy; ring,?_⟩
  intro m
  refine ⟨d*N,⟨by positivity,mul_le_mul_of_nonneg_right hd' (by positivity)⟩,?_⟩
  rw [←hn]
  unfold energy
  field_simp
  ring

theorem readout (hN : 0 < N) (hr : 1536 ≤ r) (hn : r^5=N)
    (hd : 0 ≤ d) (hd' : d ≤ r) (hc : |d-r/24| ≤ 7) :
    let ψ := state N (wave (energy r d) 1)
    (N:ℝ)/2-384*r^4 ≤ expval (jx N) ψ ∧ squeezeWitness ψ (10^6/r^4) := by
  have hr' : 1 ≤ r := by linarith
  have hp : 0 < r := by linarith
  have h := regular hN hr' hn hd hd'
  have he : (N:ℝ)/2-384*r^4 ≤ expval (jx N) (state N (wave (energy r d) 1)) := by
    apply le_trans _ (h.contrast hN zero_le_one (show 0 ≤ 15*r by positivity)
        (by ring_nf; exact le_rfl) (mul_one _))
    have hh : (15*r + 2*(r^2/2))^2 ≤ (16*r^2)^2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    linarith only [hh]
  refine ⟨he,RegularProfile.from_residual hN (r^2/2) 14336
    (even_mean (h.symmetry 1) N) (le_trans ?_ he) (residual hN hr' hn hd hd' hc) ?_⟩
  · rw [←hn]
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ r^4 by positivity)]
  · field_simp
    linarith only [show 0 ≤ r^4 by positivity]

end Squeezing.QuarticReadout
