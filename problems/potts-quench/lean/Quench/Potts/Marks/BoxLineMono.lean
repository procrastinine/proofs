module

public import Quench.Potts.Marks.BoxShorten
public import Quench.Matrices.GramMonotone

/-!
# Monotonicity between separated times and a lower bound for the time average
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Matrix SpinTorus
variable {C : Type*} [Fintype C] [DecidableEq C]
    {n m j k t s : ℕ} {l : ℝ} {P : Bulk l} {S : RowSpectrum C n}
local notation "X" => (Fin n → C)
local notation "B" => SpinTorus.transfer C n (SpinTorus.scale P) (SpinTorus.bond l)

open Heat

theorem boxPhase_swap (S : RowSpectrum C n) (k : ℕ) (a b : X) :
    S.boxPhase k a b = S.boxPhase k b a := by
  have hr : S.ratio b a = star (S.ratio a b) := by
    rw [ratio,ratio,star_mul,star_star]
  rw [boxPhase,boxPhase,hr,← norm_star]
  simp only [star_mul,star_inv₀,star_natCast,star_sum,star_pow,mul_comm]

variable [NeZero n] [NeZero m] [Nonempty C] (D : Calibrated C P)
include D

theorem box_sum_mono (S : RowSpectrum C n) (Y : BoxMark C j) {u : ℕ}
    (W : X → X → ℝ) (hp : ∀ a b, 0 ≤ W a b) (hw : ∀ a b, W a b = W b a)
    (hu : u ≤ t) (ht : t ≤ s) :
    (∑ a, ∑ b, S.boxWeight P Y t s a b * W a b) ≤
      ∑ a, ∑ b, S.boxWeight P Y u (s+(t-u)) a b * W a b := by
  have hh (t s : ℕ) : 2 * (∑ a, ∑ b, S.boxWeight P Y t s a b * W a b) =
      ∑ a, ∑ b, (S.base P a^s * S.base P b^t + S.base P a^t * S.base P b^s) *
        (‖S.boxEntry P Y a b‖^2 * W a b) := by
    rw [two_mul]
    conv_lhs => rhs;rw [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [boxWeight,boxWeight,S.box_swap D Y a b,norm_star,hw b a]
    ring
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2),hh,hh]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (Gram.two_powers (S.base_nonneg _ _) (S.base_nonneg _ _) hu ht)
      (mul_nonneg (sq_nonneg _) (hp _ _))

theorem Orthonormal.box_line_mono (ho : S.Orthonormal) (Y : BoxMark C j)
    (k : ℕ) (i q : Fin m) (hi : j < i.val) (hq : i.val ≤ q.val) (hm : 2*q.val ≤ m) :
    Y.line P n k q ≤ Y.line P n k i := by
  rw [ho.box_line D _ _ _ (by omega) (by omega),ho.box_line D _ _ _ hi (by omega),
    show m-i.val-(j+1) = (m-q.val-(j+1)) + ((q.val-(j+1))-(i.val-(j+1))) by omega]
  exact S.box_sum_mono D _ _ (S.boxPhase_nonneg _) (S.boxPhase_swap _) (by omega) (by omega)

theorem Orthonormal.box_axis_mono (ho : S.Orthonormal) (Y : BoxMark C j)
    (i q : Fin m) (hi : j < i.val) (hq : i.val ≤ q.val) (hm : 2*q.val ≤ m) :
    Y.pair P q (0:Fin n) ≤ Y.pair P i (0:Fin n) := by
  rw [ho.box_axis D _ _ (by omega) (by omega),ho.box_axis D _ _ hi (by omega)]
  have he := S.box_sum_mono D Y (s := m-q.val-(j+1)) (t := q.val-(j+1)) (u := i.val-(j+1))
    (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => rfl) (by omega) (by omega)
  simpa only [mul_one,
    show (m-q.val-(j+1)) + ((q.val-(j+1))-(i.val-(j+1))) = m-i.val-(j+1) by omega] using he

theorem Orthonormal.line_block (ho : S.Orthonormal) (Y : BoxMark C j)
    (hp : ∀ (i : Fin m) (p : Fin n), 0 ≤ Y.pair P i p)
    (hk : 4*(j+1) ≤ k) (q : Fin m) (hq : k ≤ q.val) (hm : 2*q.val ≤ m) :
    Y.line P n k q ≤ 2 * Y.block P n m k := by
  have hk' : 0 < k := by omega
  let _ : NeZero k := ⟨hk'.ne'⟩
  let x := Y.line P n k q
  have hx : 0 ≤ x := Y.line_nonneg _ hp q
  have he : x ≤ Y.block P n m k + x/2 := by
    rw [Y.block_distance _ (by omega)]
    refine le_trans (intervalMean_const (j := k) _).ge ?_
    conv_rhs => rhs;rw [← intervalMean_const (j := k) (x/2)]
    rw [← intervalMean_add]
    refine intervalMean_mono fun a => ?_
    have hv := BoxMark.thin_interval (j := j) x hx a
    have ht : (2*(j+1:ℕ):ℝ)/k*x ≤ x/2 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      have hn : (4:ℝ)*(j+1:ℕ) ≤ k := by exact_mod_cast hk
      linarith [mul_le_mul_of_nonneg_right hn hx]
    refine le_trans (intervalMean_const (j := k) _).ge (le_trans ?_ (add_le_add le_rfl (hv.trans ht)))
    rw [← intervalMean_add]
    refine intervalMean_mono fun b => ?_
    by_cases h : distance a b ≤ j
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_left (Y.line_nonneg _ hp _)
    rw [ite_eq_right h,add_zero]
    have ht' := distance_lt a b
    have hv' : (Fin.ofNat m (distance a b)).val = distance a b := Nat.mod_eq_of_lt (by omega)
    exact ho.box_line_mono D _ k _ q (by omega) (by omega) hm
  change x ≤ _
  linarith

end Quench.Potts.RowSpectrum
