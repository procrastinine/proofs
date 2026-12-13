module

public import Quench.Three.Line.Outside
public import Quench.Three.Line.Sum
public import Quench.Potts.Columns.Centred

/-!
# Longer circumferences can be compared through the infinite line
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus RowSpectrum Real Spectral
open scoped Classical

variable {M m l : ℕ} {f : Colour → ℝ}
local notation "Ω₀" => (ringVacuum Colour M)
local notation "X" => (Fin M → Colour)

namespace Window

open Spatial
variable {β A : ℝ} {n L : ℕ}

theorem away (hM : 0 < M) (hl : circumference M ≤ L) (hj : j ≤ L-j) :
    exp (-((L-j:ℕ):ℝ)/(8*M)) ≤ cost M j := by
  by_cases he : near M j
  · exact margin_decay hM he hl
  refine le_trans ?_ (outer hM he)
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg
    (by exact_mod_cast hj)) (by positivity))

theorem cut_compare (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1)
    (hM : 0 < M) (hβ : 0 < β) (e : ℝ) (hn : 0 < n) (hr : Spatial.ratio Colour e β n < 1)
    (hL : 2*n ≤ L) (hl : circumference M ≤ L)
    (hh : ∀ j : ℕ, Spatial.ratio Colour e β n ^ (j/n) ≤ A * exp (-(j:ℝ)/(8*M)))
    (ha : 0 < A) (k : ℤ) (i : ℤ) :
    |cutMode e β f k L i - (lineMode e β f k i.natAbs).re| ≤
      8*A*cost M i.natAbs := by
  by_cases hi : included L i
  · have hj := included_abs hi
    have hm := mode_error hβ.le e (by norm_num) (spin_sup hv) hn hr
      (show i.natAbs+n ≤ L by omega) k
    have he := (hh (L-i.natAbs)).trans (mul_le_mul_of_nonneg_left
      (away (j := i.natAbs) hM hl (by omega)) ha.le)
    rw [cutMode,ite_eq_left hi,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hm.trans (by linarith))
  have h₁ : circumference M ≤ 2*i.natAbs :=
    hl.trans (le_of_not_gt (mt included_of_abs hi))
  have ht := away (j := i.natAbs) hM h₁ (by omega)
  rw [show 2*i.natAbs-i.natAbs = i.natAbs by omega] at ht
  have he := (hh i.natAbs).trans (mul_le_mul_of_nonneg_left ht ha.le)
  have hm := mode_decay hβ.le e (by norm_num) (spin_sup hv) hf hn hr k i.natAbs
  rw [cut_absent hi,zero_sub,abs_neg]
  refine (Complex.abs_re_le_norm _).trans (hm.trans ?_)
  linarith [pow_nonneg (Spatial.ratio_nonneg Colour hβ.le e hn) (i.natAbs/n)]

def cutSample (e β : ℝ) (f : Colour → ℝ) (k : ℤ) (p : ℝ) (L M : ℕ) :=
  (∑' j : ℤ, cos (p*j) * cutMode e β f k L j)/M

theorem cut_bound (hf : ∑ i, f i = 0) (hv : FK.spinVariance f = 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ M : ℕ in atTop, ∀ β : ℝ, |velocity ell*β-M| ≤ 1 →
      ∀ L, circumference M ≤ L → ∀ (e : ℝ) (k : ℤ) (p : ℝ),
        |cutSample e β f k p L M - coefficient e β f p k / M| ≤
          B * (M:ℝ)^(-(79/80:ℝ)) := by
  obtain ⟨A,hA,h⟩ := thermal_test (d := 1/4) (by norm_num) (by linarith [pi_gt_three])
  refine ⟨16386*(8*exp (1/4*A)),by positivity,?_⟩
  filter_upwards [late h,log_length A,eventually_gt_atTop 0] with M he ha hM
  intro β ht L hl e k p
  obtain ⟨hβ,n,hn,h₁,h₂⟩ := he β ht
  have hx (j) := ((h₂ e).2 j).trans (mul_le_mul_of_nonneg_left
    (block_decay hM hβ ht j) (exp_pos _).le)
  unfold cutSample coefficient
  exact compare hM (by positivity) (cut_sum e β f p k L) fun i =>
    (cos_le _ _ _).trans (cut_compare hf hv hM hβ e hn (h₂ e).1
      (spatial_block hM ht hA ha h₁ hl) hl hx (exp_pos _) k i)

end Window

end Quench.Potts.Three.Magnetic
end
