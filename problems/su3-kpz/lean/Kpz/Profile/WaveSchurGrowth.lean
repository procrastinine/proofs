module

public import Kpz.Profile.WaveSchurSpectral
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Summability of the spectral derivatives

On a fixed interval in the real spectral parameter all the factors
multiplying a Schur coefficient have at most exponential growth. Each
coefficient supplies a factorial denominator, including for the first
derivatives and products of derivatives of the kernel coordinates.
-/

@[expose] public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Kpz.Profile.Schur.Axis

def Growth (s : Set ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ A T : ℝ, 0 ≤ A ∧ 0 ≤ T ∧ ∀ n t, t ∈ s → |f n t| ≤ A*T^n

def Majorant (s : Set ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ u : ℕ → ℝ, Summable u ∧ ∀ n t, t ∈ s → ‖f n t‖ ≤ u n

variable {s : Set ℝ} {f g : ℕ → ℝ → ℝ} {b : ℝ → ℕ → ℝ} {L : ℝ}

namespace Growth

theorem bounded {A : ℝ} (ha : 0 ≤ A) (h : ∀ n t, t ∈ s → |f n t| ≤ A) :
    Growth s f :=
  ⟨A,1,ha,zero_le_one,by simpa using h⟩

theorem const (s : Set ℝ) (a : ℝ) : Growth s (fun _ _ => a) :=
  bounded (abs_nonneg a) (fun _ _ _ => le_rfl)

theorem index (s : Set ℝ) : Growth s (fun n _ => (n:ℝ)) := by
  refine ⟨1,2,by norm_num,by norm_num,fun n _ _ => ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _),one_mul]
  change (n:ℝ) ≤ (2:ℝ)^n
  exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le

theorem at_point (h : Growth s f) {x : ℝ} (hx : x ∈ s) :
    Growth s (fun n _ => f n x) := by
  obtain ⟨A,T,ha,ht,hf⟩ := h
  exact ⟨A,T,ha,ht,fun n _ _ => hf n x hx⟩

theorem next (h : Growth s f) : Growth s (fun n => f (n+1)) := by
  obtain ⟨A,T,ha,ht,hf⟩ := h
  refine ⟨A*T,T,mul_nonneg ha ht,ht,fun n t hx => (hf (n+1) t hx).trans_eq ?_⟩
  rw [pow_succ]
  ring

theorem add (h : Growth s f) (k : Growth s g) : Growth s (fun n t => f n t + g n t) := by
  obtain ⟨A,T,ha,ht,hf⟩ := h
  obtain ⟨B,U,hb,hu,hg⟩ := k
  refine ⟨A+B,T+U,add_nonneg ha hb,add_nonneg ht hu,fun n t hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((hf n t hx).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht (le_add_of_nonneg_right hu) _) ha))
    ((hg n t hx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu (le_add_of_nonneg_left ht) _) hb)))

theorem neg (h : Growth s f) : Growth s (fun n t => -f n t) := by simpa [Growth] using h

theorem sub (h : Growth s f) (k : Growth s g) : Growth s (fun n t => f n t - g n t) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Growth s f) (k : Growth s g) : Growth s (fun n t => f n t * g n t) := by
  obtain ⟨A,T,ha,ht,hf⟩ := h
  obtain ⟨B,U,hb,hu,hg⟩ := k
  refine ⟨A*B,T*U,mul_nonneg ha hb,mul_nonneg ht hu,fun n t hx => ?_⟩
  rw [abs_mul,mul_pow,mul_mul_mul_comm A]
  exact mul_le_mul (hf n t hx) (hg n t hx) (abs_nonneg _) (by positivity)

theorem pow (h : Growth s f) (k : ℕ) : Growth s (fun n t => f n t ^ k) := by
  obtain ⟨A,T,ha,ht,hf⟩ := h
  refine ⟨A^k,T^k,by positivity,by positivity,fun n t hx => ?_⟩
  rw [abs_pow, pow_right_comm T,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf n t hx) _

theorem series (hf : Growth s f) (h : ScalarFlow b) (hL : 0 ≤ L)
    {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ |b L n|) : Majorant s (fun n t => u n * f n t) := by
  obtain ⟨A,T,ha,ht,hf⟩ := hf
  refine ⟨_,(summable_pow_div_factorial (2*L*T)).mul_left A, fun n t hx => ?_⟩
  rw [norm_eq_abs,abs_mul]
  refine (mul_le_mul ((hu n).trans (h.factorial hL n)) (hf n t hx)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem weighted (hf : Growth s f) (h : ScalarFlow b) (hL : 0 ≤ L) :
    Majorant s (fun n t => b L n * f n t) :=
  hf.series h hL (fun _ => le_rfl)

theorem shifted (hf : Growth s f) (h : ScalarFlow b) (hL : 0 ≤ L) :
    Majorant s (fun n t => b L (n+1) * f n t) := by
  refine hf.series h hL fun n => ?_
  rcases hL.eq_or_lt with rfl|hp
  · rw [h.initial,abs_zero]
    exact abs_nonneg _
  rw [abs_of_pos (h.positive hp _),abs_of_pos (h.positive hp _)]
  exact (h.decreasing hp (Nat.lt_succ_self _)).le

end Growth

namespace Majorant

theorem add (h : Majorant s f) (k : Majorant s g) :
    Majorant s (fun n t => f n t + g n t) := by
  obtain ⟨_,hu,hf⟩ := h
  obtain ⟨_,hv,hg⟩ := k
  exact ⟨_,hu.add hv,fun n t hx => (norm_add_le _ _).trans (add_le_add (hf n t hx) (hg n t hx))⟩

theorem summable (h : Majorant s f) {t : ℝ} (ht : t ∈ s) : Summable (fun n => f n t) := by
  obtain ⟨_,hu,hf⟩ := h
  exact hu.of_norm_bounded fun n => hf n t ht

theorem limit (h : Majorant s f) {t : ℝ} (ht : t ∈ s) :
    Tendsto (fun n => f n t) atTop (𝓝 0) := (h.summable ht).tendsto_atTop_zero

theorem derivative (h : Majorant (Ioo (-L) L) g) {t : ℝ} (ht : t ∈ Ioo (-L) L)
    (hf : Summable (fun n => f n t))
    (hd : ∀ n x, HasDerivAt (f n) (g n x) x) :
    HasDerivAt (fun u => ∑' n, f n u) (∑' n, g n t) t := by
  obtain ⟨_,hu,hg⟩ := h
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n x _ => hd n x) hg ht hf ht

end Majorant

end Kpz.Profile.Schur.Axis
