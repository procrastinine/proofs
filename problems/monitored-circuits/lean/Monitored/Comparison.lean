module

public import Monitored.ArrangeForm

/-!
# Resolvent comparison for arbitrary balanced exchange patterns
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Monitored.Exclusion

variable {I E α : Type*} [DecidableEq I] (A : E → Bool → I)

variable [Fintype I] [Fintype E] [DecidableEq E] [Fintype α] [DecidableEq α]

def paid (A : E → Bool → I) (w : E → ℝ) (g : Bits I → ℝ) :=
  ∑ e, w e * price g (A e false) (A e true)

def independentR (J : Finset I) (f : Bits I → ℝ) (r : ℝ) :=
  ∑ a, fourier f a ^ 2 / (1 + r * (selected J a).card)

theorem charge_le (P : Bonds E) {w : E → ℝ} (hp : ∀ e, P.p e ≤ w e)
    (g : Bits I → ℝ) : P.avg (fun x => charge A x g) ≤ paid A w g := by
  simp only [charge,paid,P.avg_sum,P.avg_mul_const]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ((active_le P e).trans (hp e))
    (price_nonneg _ _ _)

theorem partial_avg (h : ∀ e, A e false ≠ A e true) (P : Bonds E) (J : Finset I)
    (hu : ∀ i, incidence (ends A) P.p i ≤ 1/4)
    {a : ℝ} (ha : 0 ≤ a) (hl : ∀ i ∈ J, a ≤ incidence (ends A) P.p i)
    (f : Bits I → ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    P.avg (fun x => Rpartial A J x f r) ≤ 6 * independentR J f (r*a/4) := by
  simp only [Rpartial,P.avg_sum,independentR,mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hh : ∀ i ∈ selected J b, a ≤ incidence (ends A) P.p i :=
    fun _ hi => hl _ (mem_filter.mp hi).1
  have hc := coverage _ (ends_card A h) P (selected J b) hu ha hh
    (t := r/2) (by positivity) (by linarith)
  have he (x : Bonds.Sample E) :
      fourier f b ^ 2 / (1+r*(total (ends A) (selected J b) x / 2)) =
      fourier f b ^ 2 * (1 / (1+r/2 * total (ends A) (selected J b) x)) := by
    rw [← mul_div_assoc (fourier f b ^ 2),mul_one,div_mul_eq_mul_div,← mul_div_assoc]
  simp only [he,P.avg_const_mul]
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg (fourier f b))).trans_eq ?_
  rw [show r/2*((selected J b).card*a/2) = r*a/4*(selected J b).card by ring]
  ring

theorem compare_form (h : ∀ e, A e false ≠ A e true) (P : Bonds E) (J : Finset I)
    (hu : ∀ i, incidence (ends A) P.p i ≤ 1/4)
    {a : ℝ} (ha : 0 ≤ a) (hl : ∀ i ∈ J, a ≤ incidence (ends A) P.p i)
    {w : E → ℝ} (hp : ∀ e, P.p e ≤ w e)
    (hn : Fintype.card α * 2 = Fintype.card I) {f : Bits I → ℝ} (hf : YesNo f)
    {m : ℕ} (hT : Tests A α f m) (g : Bits I → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (c : ℝ) :
    2 * pairing (f - fun _ => c) g - pairing g g - t * paid A w g ≤
      12 * independentR J (f - fun _ => c) (slow m*t/4*a/4) := by
  have hr : 0 ≤ slow m*t/4 := div_nonneg (mul_nonneg (slow_pos _).le ht) (by norm_num)
  have hr' : slow m*t/4 ≤ 1 := by linarith [mul_le_of_le_one_left ht (slow_le m)]
  have hb := P.avg_mono fun x => bound_sample A h x hn hf hT J g ht ht' c
  rw [P.avg_sub,P.avg_const,P.avg_const_mul,P.avg_const_mul] at hb
  have hh := partial_avg A h P J hu ha hl (f - fun _ => c) hr hr'
  linarith only [hb,hh,mul_le_mul_of_nonneg_left (charge_le A P hp g) ht]

def Solves (L : (Bits I → ℝ) → Bits I → ℝ) (f g : Bits I → ℝ) (t : ℝ) :=
  ∀ x, f x = g x + t * L g x

theorem Solves.identity {L : (Bits I → ℝ) → Bits I → ℝ} {f g : Bits I → ℝ} {t : ℝ}
    (h : Solves L f g t) :
    pairing f g = pairing g g + t * pairing (L g) g := by
  unfold Solves at h
  simp only [pairing,h,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

/-- No symmetry of L is required. The vector g solves the resolvent equation,
and the dissipated energy dominates the chosen exchange weights. The number of
coordinates is even, allowing the addition of an unused bit. -/
theorem compare_resolvent (h : ∀ e, A e false ≠ A e true) (P : Bonds E) (J : Finset I)
    (hu : ∀ i, incidence (ends A) P.p i ≤ 1/4)
    {a : ℝ} (ha : 0 ≤ a) (hl : ∀ i ∈ J, a ≤ incidence (ends A) P.p i)
    {w : E → ℝ} (hp : ∀ e, P.p e ≤ w e)
    (hn : Fintype.card α * 2 = Fintype.card I) {f : Bits I → ℝ} (hf : YesNo f)
    {m : ℕ} (hT : Tests A α f m)
    {L : (Bits I → ℝ) → Bits I → ℝ} (hd : ∀ y, paid A w y ≤ pairing (L y) y)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (c : ℝ)
    (g : Bits I → ℝ) (hg : Solves L (f - fun _ => c) g t) :
    pairing (f - fun _ => c) g ≤
      12 * independentR J (f - fun _ => c) (slow m*t/4*a/4) := by
  linarith only [hg.identity, mul_le_mul_of_nonneg_left (hd g) ht,
    compare_form A h P J hu ha hl hp hn hf hT g ht ht' c]

end Monitored.Exclusion
