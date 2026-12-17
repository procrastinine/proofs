import Kpz.ThermalCurrent.Products
import Kpz.ThermalCurrent.Weak

/-!
# Averaging the current on a fixed number of scales

We use the off-diagonal overlap estimate of gt:eq:average. In a product
of \(N\) sweeps we bound the first \(r\) lags by contraction. The later
lags only require a bound of order \(1/N\) times the previous squared
norm. Taking \(N=r^{2m+2}\) decreases that norm by a factor \(r^{2m}\).
A fixed number of such steps suffices for a prescribed loss in the
transport exponent.
-/

noncomputable section

open Real
open scoped InnerProductSpace

namespace Kpz.ThermalCurrent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Separate the first few lags of a row from its later correlations. -/
theorem mean_step {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (y : H) {r N : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ N) {V : ℝ} (hy : ‖y‖ ^ 2 ≤ V)
    (hm : ∀ n ∈ Finset.Ico r N, ‖⟪y,(T^n) y⟫_ℂ‖ ≤ V/N) :
    ‖fejer T N y‖ ^ 2 ≤ (1 + 2 * r) * V / N := by
  have hn' := hr.trans hn
  have hn₀ : 0 < (N:ℝ) := by exact_mod_cast hn'
  have hv := (sq_nonneg _).trans hy
  have h₁ : ∑ n ∈ Finset.Ico 1 r, ‖⟪y,(T^n) y⟫_ℂ‖ ≤ (r - 1:ℝ) * V := by
    calc
      _ ≤ ∑ _ ∈ Finset.Ico 1 r, V := by
        apply Finset.sum_le_sum
        intro n _
        refine (norm_inner_le_norm _ _).trans ?_
        refine (mul_le_mul_of_nonneg_left (norm_apply_le_of_norm_le_one _
          (norm_pow_le_one _ hT n) _) (norm_nonneg y)).trans ?_
        rwa [← sq]
      _ = _ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hr]; simp
  have h₂ : ∑ n ∈ Finset.Ico r N, ‖⟪y,(T^n) y⟫_ℂ‖ ≤ V := by
    calc
      _ ≤ ∑ _ ∈ Finset.Ico r N, V / N := Finset.sum_le_sum hm
      _ = (N-r:ℕ) * (V / N) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (N:ℝ) * (V / N) := by gcongr; exact Nat.sub_le ..
      _ = V := by field_simp
  refine (CurrentBound.fejer_bound T hT y N hn').trans ?_
  rw [← Finset.sum_Ico_consecutive _ hr hn]
  calc
    _ ≤ (N:ℝ)⁻¹ * V + 2 * (N:ℝ)⁻¹ * ((r - 1:ℝ) * V + V) := by
      gcongr
    _ = _ := by ring

/-- The loss \(L\) in a local overlap estimate. Its dependence on the
large cutoff \(U\) is logarithmic. The dependence on the number of
sweeps occurs separately and can be polynomial. -/
def loss (C : ℝ) (d : ℕ) (U : ℕ) := C * Real.log (U : ℝ) ^ d

/-- All momenta on one common set of full measure. The same list of
row sizes and numbers of sweeps must work at every momentum in that set. -/
structure Family {ι : Type} (I : ι → MeasureTheory.Measure ℝ) where
  F : ∀ k, Realization (I k)
  cut : ∀ k, ℕ → Cut (F k).V (F k).x

variable {ι : Type} {I : ι → MeasureTheory.Measure ℝ}

def Family.T (R : Family I) (k : ι) (s : ℕ) := (R.cut k s).T

def Family.applied (R : Family I) (G : List (ℕ × ℕ)) (k : ι) :=
  prodOp (R.T k) G (R.F k).x

/-- The bound on a correlation after a product of previous averages.
Here \(a^2\) is the size of the previous gain, \(s\) the new register
size, \(N\) the number of sweeps. The dependence on the old cost and on
\(N\) occurs in two distinct size conditions. The input norm bound
is uniform in momentum, as required for the wave packet estimate. -/
def MixedAt (R : Family I) (M L : ℝ) (d U : ℕ) : Prop :=
  ∀ (G : List (ℕ × ℕ)) (a N s : ℕ), Valid G → 1 ≤ a → 1 ≤ N → 1 ≤ s →
    1 + cost G ≤ U → a^2 * N ≤ U → s ≤ U →
    (∀ k, ‖R.applied G k‖ ^ 2 ≤ M / (a:ℝ)^2) →
    (1 + (cost G:ℝ)) * L^2 ≤ (s:ℝ)^2 →
    L * (N:ℝ)^d ≤ s →
    ∀ n : ℕ, L ≤ n → n < N →
      ∀ k, ‖⟪R.applied G k, (R.T k s ^ n) (R.applied G k)⟫_ℂ‖ ≤
        L * (N:ℝ)^d / ((a:ℝ) * s) + (U:ℝ)⁻¹

private lemma lag_bound {M L : ℝ} {a N s U r d : ℕ}
    (hM : 2 ≤ M) (hl : L ≤ r)
    (ha : 1 ≤ a) (hn : 1 ≤ N) (hs : 1 ≤ s)
    (hu : a^2 * N ≤ U) (hcost : r * a * N ^ (d+1) ≤ s) :
    L * (N:ℝ)^d / ((a:ℝ) * s) + (U:ℝ)⁻¹ ≤ M / (a:ℝ)^2 / N := by
  have ha₀ : 0 < (a:ℝ) := by exact_mod_cast ha
  have hn₀ : 0 < (N:ℝ) := by exact_mod_cast hn
  have hs₀ : 0 < (s:ℝ) := by exact_mod_cast hs
  have hu' : (a:ℝ)^2 * N ≤ U := by exact_mod_cast hu
  have hcost' : (r:ℝ) * a * (N:ℝ)^(d+1) ≤ s := by exact_mod_cast hcost
  have h₁ : L * (N:ℝ)^d / ((a:ℝ) * s) ≤ ((a:ℝ)^2 * N)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ (r:ℝ) * (N:ℝ)^d * ((a:ℝ)^2 * N) := by gcongr
      _ = (a:ℝ) * ((r:ℝ) * a * (N:ℝ)^(d+1)) := by ring
      _ ≤ _ := by gcongr
  have h₂ : (U:ℝ)⁻¹ ≤ ((a:ℝ)^2 * N)⁻¹ := by
    rw [← one_div, ← one_div]; exact one_div_le_one_div_of_le (by positivity) hu'
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul, ← div_eq_mul_inv, div_mul_eq_div_div]
  gcongr

theorem MixedAt.step {R : Family I} {M L : ℝ} {d U : ℕ}
    (mix : MixedAt R M L d U) (hM : 2 ≤ M)
    {G : List (ℕ × ℕ)} {a N s r g : ℕ}
    (hg : Valid G) (ha : 1 ≤ a) (hr : 3 ≤ r) (hn : r ≤ N) (hs : 1 ≤ s)
    (hL : 0 ≤ L) (hl : L ≤ r) (hu : a^2 * N ≤ U) (hsu : s ≤ U)
    (hgu : 1 + cost G ≤ U) (hprev : ∀ k, ‖R.applied G k‖^2 ≤ M / (a:ℝ)^2)
    (hcost : (1 + cost G)*r^2 ≤ s^2) (hsize : r*a*N^(d+1) ≤ s)
    (hgain : (1 + 2*r)*g^2 ≤ N) (hg₁ : 1 ≤ g) :
    ∀ k, ‖R.applied ((s,N)::G) k‖^2 ≤ M / ((a*g:ℕ):ℝ)^2 := by
  intro k
  have hr' : 1 ≤ r := by omega
  have hn' := hr'.trans hn
  have hn₀ : 0 < (N:ℝ) := by exact_mod_cast hn'
  have ha₀ : 0 < (a:ℝ) := by exact_mod_cast ha
  have hg₀ : 0 < (g:ℝ) := by exact_mod_cast hg₁
  have hcost' : (1 + (cost G:ℝ)) * L^2 ≤ (s:ℝ)^2 := by
    calc
      _ ≤ (1 + (cost G:ℝ)) * (r:ℝ)^2 := by gcongr
      _ ≤ _ := by exact_mod_cast hcost
  have hsize' : L * (N:ℝ)^d ≤ s := by
    have hl' : L * (N:ℝ)^d ≤ (r:ℝ) * (N:ℝ)^d := by gcongr
    apply hl'.trans
    have h : r * N^d ≤ s := by
      refine le_trans ?_ hsize
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ ha)
        (Nat.pow_le_pow_right hn' (Nat.le_succ _))
    exact_mod_cast h
  have hm := mix G a N s hg ha hn' hs hgu hu hsu hprev hcost' hsize'
  have ht : ‖R.T k s‖ ≤ 1 := (R.cut k s).contraction
  have step := mean_step ht _ hr' hn (hprev k) (fun n hn => by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hn
    exact (hm n (hl.trans (by exact_mod_cast h₁)) h₂ k).trans
      (lag_bound hM hl ha hn' hs hu hsize))
  rw [Family.applied, prodOp, mul_apply_eq_comp]
  refine step.trans ?_
  have hg' : (1+2*(r:ℝ))*(g:ℝ)^2 ≤ N := by exact_mod_cast hgain
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hg' (by linarith : 0 ≤ M)]

end Kpz.ThermalCurrent
