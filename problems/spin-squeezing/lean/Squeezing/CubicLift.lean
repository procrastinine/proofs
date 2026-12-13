module

public import Squeezing.QuarticFloor

@[expose] public section

/-!
# Recovering an unwrapped cubic coefficient

An arithmetic progression of four good charges bounds a third
difference modulo 2π. The availability of every integer step up to
a fixed fraction of √N lets us bound the ordinary third difference
whenever the single-step coefficient starts on the principal branch.
-/

noncomputable section
namespace Squeezing.ChargeWave
open ChainOperators Conjecture

theorem distance_neg (a : ℝ) : distance (-a) = distance a := by
  rw [dist_formula,dist_formula,neg_div,Real.sin_neg,mul_neg,abs_neg]

theorem distance_difference (a b : ℝ) : distance (a-b) ≤ distance a + distance b := by
  rw [sub_eq_add_neg]
  apply (distance_add _ _).trans
  rw [distance_neg]

theorem distance_short {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2) : a ≤ 2 * distance a := by
  have h := Real.sin_ge_sub_cube (show 0 ≤ a/2 by positivity)
  have hc : (a/2)^3 ≤ a/2 := by
    simpa only [pow_one] using pow_le_pow_of_le_one
      (show 0 ≤ a/2 by positivity) (by linarith : a/2 ≤ 1) (show 1 ≤ 3 by decide)
  rw [dist_formula]
  linarith only [h,hc,ha,le_abs_self (2*Real.sin (a/2))]

theorem lift_cubic {a d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) (hd : d ≤ 1/8)
    (k : ℕ) (hb : ∀ j ≤ k, distance (a*(j:ℝ)^3) ≤ d) :
    a*(k:ℝ)^3 ≤ 2*d := by
  induction k with
  | zero =>
    have h := hb 0 le_rfl
    norm_num [distance,phase] at h ⊢
    linarith
  | succ k ih =>
    have h := ih (fun j hj => hb j (by omega))
    refine (distance_short (by positivity) ?_).trans
      (mul_le_mul_of_nonneg_left (hb _ le_rfl) (by norm_num))
    by_cases hk : k = 0
    · simpa [hk]
    have hstep : (k.succ:ℝ) ≤ 2*k := by exact_mod_cast (show k.succ ≤ 2*k by omega)
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hstep 3) ha
    linarith only [h,hp,hd]

def cubic (a c m : ℝ) := a*m+c*(m^3+m)

theorem cubic_chord (a c t m : ℝ) :
    chord (wave (fun r => a*r^2+c*r^4) t) m = distance (cubic (4*t*a) (8*t*c) m) := by
  rw [difference]
  unfold cubic
  congr 1
  ring

theorem third_difference {a c m k D : ℝ}
    (h0 : distance (cubic a c m) ≤ D) (h1 : distance (cubic a c (m+k)) ≤ D)
    (h2 : distance (cubic a c (m+2*k)) ≤ D) (h3 : distance (cubic a c (m+3*k)) ≤ D) :
    distance (6*c*k^3) ≤ 8*D := by
  have he : 6*c*k^3 = (cubic a c (m+3*k) + 3*cubic a c (m+k)) -
      (3*cubic a c (m+2*k)+cubic a c m) := by unfold cubic; ring
  have hm (y : ℝ) : distance (3*y) ≤ 3*distance y := by
    simpa only [Nat.cast_ofNat] using distance_mul 3 y
  rw [he]
  apply (distance_difference _ _).trans
  apply (add_le_add (distance_add _ _) (distance_add _ _)).trans
  linarith only [h0,h1,h2,h3,hm (cubic a c (m+k)),hm (cubic a c (m+2*k))]

variable {N : ℕ} {a c t m L δ x : ℝ}

theorem Fit.unwrapped (h : Fit N (wave (fun r => a*r^2+c*r^4) t) δ m L)
    (hN : 10^10 ≤ N) (hc : 0 ≤ 8*t*c) (hu : 6*(8*t*c) ≤ 2)
    (hx : x = m/(2*L)) (hs : x ≤ 1/10^6) :
    24*(8*t*c)*m^3 ≤ 1 := by
  have hn : (100000:ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hN
  have hm : 0 < m := by linarith [h.low]
  have hl : 0 < L := by linarith [h.big]
  have hxx := (eq_div_iff (by positivity : 2*L ≠ 0)).1 hx
  let K := ⌊Real.sqrt N/32⌋₊
  have hk : (K:ℝ) ≤ Real.sqrt N/32 := Nat.floor_le (by positivity)
  have hk' : Real.sqrt N / 32 < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have hb (j : ℕ) (hj : j ≤ K) :
      distance (6*(8*t*c)*(j:ℝ)^3) ≤ 8192*x := by
    obtain ⟨r,h0,h1,h2,h3⟩ := h.steps j ((Nat.cast_le.mpr hj).trans hk)
    have hd {y : ℝ} (hy : L * chord (wave (fun r => a*r^2+c*r^4) t) y ≤
        Real.sqrt N/4) : distance (cubic (4*t*a) (8*t*c) y) ≤ 1024*x := by
      rw [cubic_chord] at hy
      apply (mul_le_mul_iff_of_pos_left hl).mp
      linarith only [hy,h.low,hxx]
    apply (third_difference (hd h0) (hd h1) (hd h2) (hd h3)).trans
    exact le_of_eq (by ring)
  have ht := lift_cubic (a:=6*(8*t*c)) (by positivity) hu
    (show 8192*x ≤ 1/8 by linarith) K hb
  have hh : m ≤ K := by linarith [h.high]
  have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hh 3) hc
  linarith only [hh',ht,hs]

end Squeezing.ChargeWave
