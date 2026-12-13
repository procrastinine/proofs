module

public import Quench.Potts.Rectangles.TiltPowers
public import Quench.Potts.Rectangles.TiltBounds
public import Quench.Potts.Rectangles.TorusComparison

/-!
# Odd circumferences and arbitrary lengths in the tilted rectangle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

variable {a b t u : ℝ}

open Spatial

variable {i j : ℕ}

variable (L : RowLine C (finRotate n)) (S : RowSpectrum C n) {w A : ℝ}

variable {ι : Type*} {f : Filter ι} {N M K : ι → ℕ} {ε : ℝ}

open TraceBound

namespace TorusBound

variable (H : TorusBound C P)
include D H

theorem tilt_any (hw : |w| ≤ H.height) (ha : 0 < a) (hb : 0 < b) :
    ∃ U : ℝ, 0 < U ∧ ∀ n k : ℕ, 4 ≤ n → 4 ≤ k →
      a*n ≤ (k:ℝ) → (k:ℝ) ≤ b*n → rectangleTrace C P n k (obliquePoint w) ≤ U := by
  obtain ⟨B,hB,h⟩ := H.tilt_bound D hw (one_div_pos.mpr hb) (4/a)
  let g := penalty C * exp (π*|w|)
  have hg : 0 ≤ g := mul_nonneg (penalty_nonneg C) (exp_pos _).le
  refine ⟨exp (g*b) * B,by positivity,?_⟩
  intro n k hn hk ha' hb'
  have hn' : 0 < n := by omega
  have h₁ := shorter_ratio hk
  have h₂ := shorter_le k
  have h₃ : 0 < shorter k := by omega
  have h₄ : 1/b * shorter k ≤ (n:ℝ) := by
    rw [one_div,inv_mul_le_iff₀ hb]
    exact le_trans (by exact_mod_cast (by omega : shorter k ≤ k)) hb'
  have h₅ : (n:ℝ) ≤ 4/a * shorter k := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm _ a]
    exact ha'.trans (by exact_mod_cast h₁)
  have hu := h _ _ h₃ (shorter_even k) hn h₄ h₅
  rw [rectangle_rotate C P h₃ hn'] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (exp_pos _).le)
  obtain ⟨S⟩ := row_spectrum C n
  rw [S.sum_eq D _ (oblique_re w),S.sum_eq D _ (oblique_re w),mul_sum]
  refine sum_le_sum fun i _ => ?_
  have ht : ‖(S.line i).bare P (obliquePoint w)‖^2 ≤ exp (g/n) := by
    simpa only [oblique_im] using D.bare_bound (S.line i) hn' (oblique_band w)
  refine (power_rel hg (sq_nonneg _) ht (by omega : shorter k ≤ k)).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
  rw [div_le_iff₀ (by positivity),mul_assoc g b]
  exact mul_le_mul_of_nonneg_left hb' hg

theorem tilt_any_upper (hw : |w| ≤ H.height) (hn : Tendsto N f atTop)
    (hk : Tendsto K f atTop) (ha : 0 < A)
    (hr : Tendsto (fun i => (K i:ℝ)/N i) f (𝓝 A)) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ i in f, rectangleTrace C P (N i) (K i) (obliquePoint w) ≤ U := by
  obtain ⟨U,hU,h⟩ := H.tilt_any D hw (half_pos ha) (show 0 < A+1 by positivity)
  refine ⟨U,hU,?_⟩
  filter_upwards [hn.eventually (eventually_ge_atTop 4),hk.eventually (eventually_ge_atTop 4),
    hr.eventually (le_mem_nhds (half_lt_self ha)),hr.eventually (ge_mem_nhds (lt_add_one A))]
    with i hn' hk' hu hv
  have : 0 < N i := by omega
  exact h _ _ hn' hk' ((le_div_iff₀ (by positivity)).mp hu)
    ((div_le_iff₀ (by positivity)).mp hv)

end TorusBound

theorem split_powers {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : |x^i-y| ≤ ε) (h₂ : |x^j-y| ≤ ε) :
    |x^(i+j)-y^2| ≤ ε * (x^i+y) := by
  rw [pow_add,show x^i*x^j-y^2 = x^i*(x^j-y)+y*(x^i-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hx i),abs_of_nonneg hy,mul_comm ε,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₂ (pow_nonneg hx i))
    (mul_le_mul_of_nonneg_left h₁ hy)

include D in
theorem Calibrated.tilt_split (h : ∀ L : RowLine C (finRotate n),
      |(‖L.bare P (obliquePoint w)‖^2)^i - exp (-(A/2) * (n * L.tiltedRate P w))| ≤ ε)
    (h' : ∀ L : RowLine C (finRotate n),
      |(‖L.bare P (obliquePoint w)‖^2)^j - exp (-(A/2) * (n * L.tiltedRate P w))| ≤ ε) :
    |rectangleTrace C P n (i+j) (obliquePoint w) - S.oblique P A w| ≤
      ε * (rectangleTrace C P n i (obliquePoint w) + S.oblique P (A/2) w) := by
  rw [S.sum_eq D _ (oblique_re w),S.sum_eq D _ (oblique_re w)]
  have he (x : ℝ) : exp (-A*x) = exp (-(A/2)*x)^2 := by
    rw [sq,← exp_add]
    congr 1
    ring
  unfold RowSpectrum.oblique
  rw [← sum_sub_distrib,← sum_add_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [he]
  exact split_powers (sq_nonneg _) (exp_pos _).le (h (S.line k)) (h' (S.line k))

end Quench.Potts
end
