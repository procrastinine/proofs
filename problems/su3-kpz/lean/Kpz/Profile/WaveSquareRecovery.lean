module

public import Kpz.Profile.WaveSquareRestriction
public import Kpz.Profile.WaveSquareStability

/-!
# Recovery of the real kernel from the moving-frame equation

The square controls a Hilbert--Schmidt norm, whereas continuation uses a
supremum bound. On each short real interval the Chebyshev kernel needs only
a logarithmic number of terms. The resulting estimate is uniform in the
side of the square.
-/

@[expose] public section

noncomputable section

open Real Set Metric

namespace Kpz.Profile.UniformColour.Certificate.Square

/-- The angular kernel Y uses radians. Its Hilbert--Schmidt norm comes
from the difference X between the mean and the limiting involution on a
circle, with the latter in the Schur basis. -/
def Dynamics (F : ℂ × ℂ → ℂ) (L n T : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
    (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
    (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (_ : Nontrivial H) (e : Basis G H) (I : HilbertIdeal E (Schur.Op H))
    (X : ℝ → E) (Y : ℝ × ℝ → ℂ),
    Moving e I X L n T ∧ Spectrum F Y ‖X T‖

variable {F : ℂ × ℂ → ℂ} {L n T r : ℝ} {N : ℕ}

def largeDisk (L : ℝ) := 10^380*L

theorem Dynamics.arc (h : Dynamics F L n T) (hL : 10^27 ≤ L) (hn : L^9 ≤ n)
    (ht : 0 ≤ T) (hT : T ≤ L) (hr : 0 < r) (hr' : r ≤ π)
    (hf : DoubleDisk (coordinates r F) (largeDisk L)) :
    arcEnergy (coordinates r F) ≤ 4*(π*(6*L*forcing L n))^2 := by
  obtain ⟨E,h₀,h₁,h₂,G,g₀,g₁,g₂,H,k₀,k₁,k₂,k₃,e,I,X,Y,hx,hy⟩ := h
  apply (hy.restriction hr hr' hf.analytic).trans
  rw [show 4*(π*(6*L*forcing L n))^2 = (2*π*(6*L*forcing L n))^2 by ring]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (hx.bound hL hn ht hT) (by positivity)) 2

private lemma truncation_error (hL : 10^27 ≤ L) (hN : 3*log L ≤ N) :
    largeDisk L * (1/100)^(2*N) ≤ 1/L^5 := by
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl₀ := zero_lt_one.trans hl
  have hs : 62 ≤ log L := by
    have hh := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith only [hh,log_ten_lower]
  have hn : 0 ≤ (N:ℝ) := by positivity
  rw [largeDisk,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,show (100:ℝ) = 10^2 by norm_num,
    Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_one]
  norm_num
  linarith only [hN,hs,log_ten_upper,mul_le_mul_of_nonneg_left log_ten_lower hn]

private lemma recovered_bound (hL : 10^27 ≤ L) (hn : L^9 ≤ n)
    (hN : 3*log L ≤ N) (hN' : (N:ℝ) < 3*log L+1) :
    ((2*N+1)*100:ℝ)^2 * (4*(π*(6*L*forcing L n)) + 3*largeDisk L*(1/100)^(2*N))
      ≤ minor L := by
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl₀ := zero_lt_one.trans hl
  have hd : 62 ≤ log L := by
    have hh := Real.log_le_log (by positivity) hL
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith only [hh,log_ten_lower]
  have ht := Real.log_pos hl
  have hs : (2*N+1)*100 ≤ 700*log L := by linarith only [hd,hN']
  let A := 10^72*(log L)^4/L^5
  have ha : 6*L*forcing L n ≤ 6*A := by
    apply (mul_le_mul_of_nonneg_left (forcing_bound hl hn) (by positivity : 0 ≤ 6*L)).trans_eq
    unfold A
    field_simp
  have hb := mul_le_mul Real.pi_lt_four.le ha
    (mul_nonneg (by positivity) (forcing_pos hl hn).le) (by norm_num)
  have he : largeDisk L * (1/100)^(2*N) ≤ A := by
    apply (truncation_error hL hN).trans
    exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith only [hd]))) (by positivity)
  have hr : 4*(π*(6*L*forcing L n)) + 3*largeDisk L*(1/100)^(2*N) ≤ 99*A := by
    linarith only [hb,he]
  have hf := forcing_pos hl hn
  have hm : 0 < largeDisk L := by unfold largeDisk; positivity
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2) hr (by positivity)
    (sq_nonneg _)).trans ?_
  unfold minor A
  field_simp
  norm_num

theorem Dynamics.real_bound (h : Dynamics F L n T) (hL : 10^27 ≤ L) (hn : L^9 ≤ n)
    (ht : 0 ≤ T) (hT : T ≤ L) (hr : 0 < r) (hr' : r ≤ π)
    (hf : DoubleDisk (coordinates r F) (largeDisk L)) :
    RealBound (coordinates r F) (minor L) := by
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl₀ := zero_lt_one.trans hl
  have hd := Real.log_pos hl
  let N := ⌈3*log L⌉₊
  have hN : 3*log L ≤ N := Nat.le_ceil _
  have hN' : (N:ℝ) < 3*log L+1 := Nat.ceil_lt_add_one (by positivity)
  have hN₀ : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hp := forcing_pos hl hn
  have hA : 0 < π*(6*L*forcing L n) := by positivity
  have hM : 0 < largeDisk L := by unfold largeDisk; positivity
  have he := h.arc hL hn ht hT hr hr' hf
  intro z v hz hv hz' hv'
  have z₀ := Complex.re_add_im z
  have v₀ := Complex.re_add_im v
  simp only [hz',hv',Complex.ofReal_zero,zero_mul,add_zero] at z₀ v₀
  have hu := hf.uniform hM.le hN₀ hA he ((Complex.abs_re_le_norm z).trans hz)
    ((Complex.abs_re_le_norm v).trans hv)
  rw [z₀,v₀] at hu
  exact hu.trans (recovered_bound hL hn hN hN')

lemma aperture_upper (w : Window) {u x : ℝ} (h : Geometry u x) : aperture w u x ≤ π := by
  have he : w.radius ≤ 4 := by cases w <;> norm_num [Window.radius]
  have hh := mul_le_mul he h.step_bounds.2 (h.positive.trans_le h.step_bounds.1).le (by norm_num)
  exact hh.trans (by linarith only [h.small,Real.pi_gt_three])

end Kpz.Profile.UniformColour.Certificate.Square
