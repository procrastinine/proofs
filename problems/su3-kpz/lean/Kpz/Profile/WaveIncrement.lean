import Kpz.Profile.WaveFrequency

/-!
# Second differences of the limiting quotient

For the cosine response in time, the first difference is bounded by a
two-thirds power of the difference of squared frequencies. The frequencies
corresponding to the points p ± h have squares (p ± h)³. Their midpoint can
therefore be estimated algebraically before taking a second difference.
-/
noncomputable section
open Real Matrix
namespace Kpz.Profile

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}
variable {B p h s : ℝ}

theorem StrongLimit.frequency_increment (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hB : 0 ≤ B) (hG : ∀ p : ℝ, G p ≤ B) (u v : ℝ) :
    |frequencyResponse G u - frequencyResponse G v| ≤ B * |u^2-v^2| ^ (2/3:ℝ) := by
  have h₁ : 0 ≤ 1 - frequencyResponse G (u-v) := by
    exact sub_nonneg.mpr (le_trans (le_abs_self _) (h.response_bounds hd hH h0 htr _))
  apply abs_le_of_sq_le_sq _ (by positivity)
  apply (h.frequency_first hd hH h0 htr u v).trans
  apply (mul_le_mul (frequencyResponse_le hG _) (frequencyResponse_le hG _)
    h₁ (by positivity)).trans_eq
  rw [sq_sub_sq,abs_mul,mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ |u+v| * |u-v|),
    Real.mul_rpow (by positivity) (by positivity)]
  norm_num
  ring

private def unitResponse (G : ℝ → ℝ) (p x : ℝ) : ℝ :=
  (1-frequencyResponse G (p^(3/2:ℝ)*x))/p^2

private lemma unitResponse_at (G : ℝ → ℝ) (hp : 0 < p) {v : ℝ} (hv : 0 ≤ v) :
    unitResponse G p (v^(3/2:ℝ)) = v^2*G (p*v) := by
  rw [unitResponse,← Real.mul_rpow hp.le hv, frequencyResponse_power G (by positivity)]
  field_simp

private lemma unit_first (hg : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hB : 0 ≤ B) (hG : ∀ p : ℝ, G p ≤ B)
    (hp : 0 < p) (x y : ℝ) :
    |unitResponse G p x - unitResponse G p y| ≤ B * |x^2-y^2|^(2/3:ℝ) := by
  rw [unitResponse,unitResponse,← sub_div,sub_sub_sub_cancel_left,abs_div,
      abs_of_pos (by positivity : 0 < p^2),div_le_iff₀ (by positivity)]
  refine (hg.frequency_increment hd hH h0 htr hB hG _ _).trans_eq ?_
  rw [mul_pow,mul_pow,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_mul hp.le,abs_sub_comm (y^2)]
  norm_num
  ring

private lemma unit_second (hg : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hG : ∀ p : ℝ, G p ≤ B) (hp : 0 < p) (x y : ℝ) :
    |unitResponse G p (x+y) + unitResponse G p (x-y) - 2*unitResponse G p x| ≤
      2*B * |y|^(4/3:ℝ) := by
  unfold unitResponse
  rw [← add_div,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity : 0 < p^2),
    div_le_iff₀ (by positivity), mul_add (p^(3/2:ℝ)), mul_sub (p^(3/2:ℝ))]
  let a := p^(3/2:ℝ)*x
  let b := p^(3/2:ℝ)*y
  rw [show 1-frequencyResponse G (a+b) + (1-frequencyResponse G (a-b))
    - 2*(1-frequencyResponse G a) =
       -(frequencyResponse G (a+b)+frequencyResponse G (a-b)-2*frequencyResponse G a)
       by ring,abs_neg]
  apply (hg.frequency_second hd hH h0 htr _ _).trans
  apply (mul_le_mul_of_nonneg_left (frequencyResponse_le hG b) (by norm_num : (0:ℝ)≤2)).trans_eq
  unfold b
  rw [abs_mul,abs_of_pos (by positivity : 0 < p^(3/2:ℝ)),
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hp.le]
  norm_num
  ring

private lemma frequency_geometry {x y : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (hx : x^2 = (1+s)^3) (hy : y^2 = (1-s)^3) (hx' : 1 ≤ x) (hy' : 0 ≤ y) :
    |x^2-y^2| ≤ 8*s ∧ |(x-y)/2| ≤ 4*s ∧ |((x+y)/2)^2 - 1^2| ≤ 16*s^2 := by
  have h₁ : |x^2-y^2| ≤ 8*s := by
    rw [hx,hy]
    have h₀ : s^3 ≤ s := by nlinarith [mul_nonneg hs (show 0 ≤ 1-s^2 by nlinarith)]
    exact abs_le.mpr (by constructor <;> nlinarith)
  have h₂ : |(x-y)/2| ≤ 4*s := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ x+y)] at h₁
    apply (le_mul_of_one_le_left (abs_nonneg (x-y)) (by linarith : 1 ≤ x+y)).trans
    linarith only [h₁]
  refine ⟨h₁,h₂,?_⟩
  have hd := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at hd
  exact abs_le.mpr (by constructor <;> nlinarith [sq_nonneg ((x-y)/2),sq_nonneg s])

private lemma power_estimates (hs : 0 < s) (hu : s ≤ 1) :
    (8*s)^(2/3:ℝ) ≤ 8*s^(2/3:ℝ) ∧
    (16*s^2)^(2/3:ℝ) ≤ 16*s^(4/3:ℝ) ∧
    (4*s)^(4/3:ℝ) ≤ 16*s^(4/3:ℝ) ∧
    s^2 ≤ s^(4/3:ℝ) ∧ s*s^(2/3:ℝ) ≤ s^(4/3:ℝ) ∧ s^3 ≤ s^(4/3:ℝ) := by
  have h8 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
    (by norm_num : (2/3 : ℝ) ≤ 1)
  have h16 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16)
    (by norm_num : (2/3 : ℝ) ≤ 1)
  have h4 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
    (by norm_num : (4/3 : ℝ) ≤ 2)
  rw [Real.rpow_one] at h8
  norm_num at h16 h4
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Real.mul_rpow (by norm_num) hs.le]
    gcongr
  · rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast_mul hs.le,
      show (↑(2:ℕ) : ℝ)*(2/3) = 4/3 by norm_num]
    gcongr
  · rw [Real.mul_rpow (by norm_num) hs.le]
    gcongr
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hs hu (by norm_num)
  · rw [mul_comm s, ← Real.rpow_add_one hs.ne']
    exact Real.rpow_le_rpow_of_exponent_ge hs hu (by norm_num)
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hs hu (by norm_num)

private lemma quotient_change {a b c : ℝ} (hB : 0 ≤ B) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hs : 0 < s) (hu : s ≤ 1)
    (h₁ : |(1+s)^2*a-(1-s)^2*b| ≤ 8*B*s^(2/3:ℝ))
    (h₂ : |(1+s)^2*a+(1-s)^2*b-2*c| ≤ 64*B*s^(4/3:ℝ)) :
    |a+b-2*c| ≤ 128*B*s^(4/3:ℝ) := by
  obtain ⟨_,_,_,hs₂,hs₃,hs₄⟩ := power_estimates hs hu
  have hab := (abs_add_le a b).trans (add_le_add ha hb)
  have hd := (abs_sub a b).trans (add_le_add ha hb)
  have h₃ : |a-b| ≤ 8*B*s^(2/3:ℝ) + 2*s*(B+B) + s^2*(B+B) := by
    calc
      _ = |(1+s)^2*a-(1-s)^2*b - 2*s*(a+b) - s^2*(a-b)| := by ring_nf
      _ ≤ _ := by
        apply (abs_sub _ _).trans
        refine add_le_add ((abs_sub _ _).trans (add_le_add h₁ ?_)) ?_
        · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*s)]
          exact mul_le_mul_of_nonneg_left hab (by positivity)
        · rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
  calc
    _ = |(1+s)^2*a+(1-s)^2*b-2*c - 2*s*(a-b) - s^2*(a+b)| := by ring_nf
    _ ≤ 64*B*s^(4/3:ℝ) + 2*s*(8*B*s^(2/3:ℝ)+2*s*(B+B)+s^2*(B+B)) + s^2*(B+B) := by
      apply (abs_sub _ _).trans
      refine add_le_add ((abs_sub _ _).trans (add_le_add h₂ ?_)) ?_
      · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*s)]
        exact mul_le_mul_of_nonneg_left h₃ (by positivity)
      · rw [abs_mul,abs_of_nonneg (sq_nonneg s)]
        exact mul_le_mul_of_nonneg_left hab (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hs₂ hB, mul_le_mul_of_nonneg_left hs₃ hB,
        mul_le_mul_of_nonneg_left hs₄ hB, show 0 ≤ B*s^(4/3:ℝ) by positivity]

/-- Before division by the square of the momentum the same calculation
estimates both the slope and the symmetric difference of the response. -/
theorem StrongLimit.weighted_increment_pair (hg : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hB : 0 ≤ B) (hG : ∀ x : ℝ, G x ≤ B)
    (hh : 0 < h) (hp : h ≤ p) :
    let s := h/p
    |(1+s)^2 * G (p+h) - (1-s)^2 * G (p-h)| ≤ 8*B*s^(2/3:ℝ) ∧
    |(1+s)^2 * G (p+h) + (1-s)^2 * G (p-h) - 2*G p| ≤ 64*B*s^(4/3:ℝ) := by
  have hp' := hh.trans_le hp
  let s := h/p
  let x := (1+s)^(3/2:ℝ)
  let y := (1-s)^(3/2:ℝ)
  let m := (x+y)/2
  let a := (x-y)/2
  let A := unitResponse G p
  have hs : 0 < s := div_pos hh hp'
  have hu : s ≤ 1 := (div_le_one hp').mpr hp
  have hn : 0 ≤ 1-s := by linarith
  have hc : ∀ z : ℝ, 0 ≤ z → (z^(3/2:ℝ))^2 = z^3 := by
    intro z hz
    rw [← Real.rpow_mul_natCast hz]
    norm_num
  have hx : 1 ≤ x := Real.one_le_rpow (by linarith) (by norm_num)
  have hy : 0 ≤ y := Real.rpow_nonneg hn _
  obtain ⟨h₁,h₂,h₃⟩ := frequency_geometry hs.le hu (hc _ (by positivity)) (hc _ hn) hx hy
  obtain ⟨hr,hm,ha,_,_,_⟩ := power_estimates hs hu
  have hfst := unit_first hg hd hH h0 htr hB hG hp'
  have hstep : |A x - A y| ≤ 8*B*s^(2/3:ℝ) := by
    refine (hfst x y).trans ?_
    rw [mul_comm (8:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg _) h₁
      (by norm_num : (0:ℝ) ≤ 2/3)).trans hr) hB
  have hmid : |A m - A 1| ≤ 16*B*s^(4/3:ℝ) := by
    refine (hfst m 1).trans ?_
    rw [mul_comm (16:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg _) h₃
      (by norm_num : (0:ℝ) ≤ 2/3)).trans hm) hB
  have hsec : |A x + A y - 2*A m| ≤ 32*B*s^(4/3:ℝ) := by
    have He := unit_second hg hd hH h0 htr hG hp' m a
    rw [show m+a = x by unfold m a; ring, show m-a = y by unfold m a; ring] at He
    apply He.trans
    rw [show 32*B*s^(4/3:ℝ) = 2*B*(16*s^(4/3:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg _) h₂
      (by norm_num : (0:ℝ) ≤ 4/3)).trans ha) (by positivity)
  have hsum : |A x + A y - 2*A 1| ≤ 64*B*s^(4/3:ℝ) := by
    refine (abs_sub_le _ (2*A m) _).trans ?_
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hsec,hmid]
  have Hx : A x = (1+s)^2 * G (p+h) := by
    rw [show p+h = p*(1+s) by unfold s; field_simp]
    exact unitResponse_at G hp' (by positivity)
  have Hy : A y = (1-s)^2 * G (p-h) := by
    rw [show p-h = p*(1-s) by unfold s; field_simp]
    exact unitResponse_at G hp' hn
  have Hz : A 1 = G p := by simpa [A] using unitResponse_at G hp' zero_le_one
  rw [Hx,Hy] at hstep
  rw [Hx,Hy,Hz] at hsum
  exact ⟨hstep,hsum⟩

/-- A scale-invariant bound away from zero. The power 4/3 is large
enough to integrate these differences in momentum. -/
theorem StrongLimit.second_increment (hg : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hB : 0 ≤ B) (hG : ∀ x : ℝ, G x ≤ B)
    (hh : 0 < h) (hp : h ≤ p) :
    |G (p+h) + G (p-h) - 2 * G p| ≤ 128*B*(h/p)^(4/3:ℝ) := by
  obtain ⟨hstep,hsum⟩ := hg.weighted_increment_pair hd hH h0 htr hB hG hh hp
  have hp' := hh.trans_le hp
  have hs : 0 < h/p := div_pos hh hp'
  have hu : h/p ≤ 1 := (div_le_one hp').mpr hp
  have hGa : ∀ t, |G t| ≤ B := fun t => by rw [abs_of_nonneg (hg.nonneg t)]; exact hG t
  exact quotient_change hB (hGa _) (hGa _) hs hu hstep hsum

end Kpz.Profile
