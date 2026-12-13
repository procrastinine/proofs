module

public import Squeezing.PhaseFit

@[expose] public section

/-!
# Phase identities at widely separated charges

The central difference of a quadratic is linear. For a quartic it has
the form c(m³+m), so its values at four charges satisfy an integral
identity. The identity descends to the unit circle and retains information
at arbitrarily late recurrences.
-/
noncomputable section
namespace Squeezing.ChargeWave

def distance (s : ℝ) := ‖phase s - 1‖

theorem difference (F : ℝ → ℝ) (t m : ℝ) :
    chord (wave F t) m = distance (t*(F (m+1)-F (m-1))) := by
  have h : phase (-t*F (m-1)) - phase (-t*F (m+1)) =
      (phase (t*(F (m+1)-F (m-1))) - 1) * phase (-t*F (m+1)) := by
    rw [sub_mul,one_mul,←phase_add,show t*(F (m+1)-F (m-1)) + -t*F (m+1) = -t*F (m-1) by ring]
  unfold chord wave distance
  rw [h,norm_mul,norm_phase,mul_one]

theorem distance_add (s t : ℝ) : distance (s+t) ≤ distance s + distance t := by
  unfold distance
  rw [phase_add,show phase s * phase t - 1 =
    (phase s-1)*phase t + (phase t-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_phase,mul_one]

theorem distance_mul (n : ℕ) (s : ℝ) : distance (n*s) ≤ n*distance s := by
  induction n with
  | zero => simp [distance,phase]
  | succ n h =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (distance_add _ _).trans (by linarith)

theorem distance_remainder (n : ℕ) (s : ℝ) :
    ‖phase (n*s) - 1 - (n:ℂ)*(phase s-1)‖ ≤ (n:ℝ)*(n-1)/2 * distance s ^ 2 := by
  induction n with
  | zero => simp [phase]
  | succ n h =>
    have he : phase ((n.succ:ℝ)*s) - 1 - (n.succ:ℂ)*(phase s-1) =
        (phase (n*s) - 1 - (n:ℂ)*(phase s-1)) + (phase (n*s)-1)*(phase s-1) := by
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,phase_add]
      ring
    rw [he,Nat.cast_succ]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have hp := mul_le_mul_of_nonneg_right (distance_mul n s) (norm_nonneg (phase s-1))
    unfold distance at *
    linarith only [h,hp]

theorem distance_lower (n : ℕ) (s : ℝ) :
    n*distance s - (n:ℝ)*(n-1)/2*distance s^2 ≤ distance (n*s) := by
  have h := norm_sub_norm_le ((n:ℂ)*(phase s-1)) (phase (n*s)-1)
  rw [norm_sub_rev ((n:ℂ)*(phase s-1)) (phase (n*s)-1),norm_mul,Complex.norm_natCast] at h
  have ht := h.trans (distance_remainder n s)
  unfold distance at *
  linarith only [ht]

theorem distance_triple (s : ℝ) (h : distance s ≤ 1/50) :
    distance (3*s) = 3*distance s - distance s^3 := by
  have hd (x : ℝ) : distance x = |2 * Real.sin (x/2)| :=
    Complex.norm_exp_I_mul_ofReal_sub_one _
  rw [hd] at h
  have hn : 0 ≤ 3 - (2 * Real.sin (s/2))^2 := by
    obtain ⟨h1,h2⟩ := abs_le.mp h
    nlinarith
  rw [hd,hd,show 3*s/2=3*(s/2) by ring,Real.sin_three_mul,
    show 2 * (3*Real.sin (s/2) - 4*Real.sin (s/2)^3) =
      (3-(2*Real.sin (s/2))^2)*(2*Real.sin (s/2)) by ring,abs_mul,abs_of_nonneg hn]
  rw [←sq_abs (2*Real.sin (s/2))]
  ring

theorem quartic_chord (c t m : ℝ) :
    chord (wave (fun r => c*r^4) t) m = distance (8*t*c*(m^3+m)) := by
  rw [difference]
  congr 1
  ring

theorem quadratic_chord (a t m : ℝ) :
    chord (wave (fun r => a*r^2) t) m = distance (4*t*a*m) := by
  rw [difference]
  congr 1
  ring

/-- This uses integral multiples of phases, so reducing them modulo
2π at different rates cannot invalidate the bound. -/
theorem quartic_identity (c t m : ℝ)
    (h : chord (wave (fun r => c*r^4) t) m ≤ 1/50) :
    let D := chord (wave (fun r => c*r^4) t)
    23 * D m ≤ D (3*m) + 4*D (m-1) + 4*D (m+1) := by
  dsimp only
  simp only [quartic_chord] at h ⊢
  let p (x : ℝ) := 8*t*c*(x^3+x)
  have hh : 23 * distance (p m) ≤ distance (35*p m) := by
    have hu := distance_lower 35 (p m)
    norm_num only [Nat.cast_ofNat] at hu
    change distance (p m) ≤ _ at h
    have hn : 0 ≤ distance (p m) := norm_nonneg _
    nlinarith only [hu,mul_le_mul_of_nonneg_left h hn,hn]
  have hp : 35 * p m = p (3*m) + 4*p (m-1) + 4*p (m+1) := by unfold p; ring
  rw [hp] at hh
  have hl := distance_mul 4 (p (m-1))
  have hr := distance_mul 4 (p (m+1))
  norm_num only [Nat.cast_ofNat] at hl hr
  exact hh.trans ((distance_add _ _).trans
    (add_le_add ((distance_add _ _).trans (add_le_add le_rfl hl)) hr))

end Squeezing.ChargeWave
