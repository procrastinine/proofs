module

public import Squeezing.PolarizationCrossover

@[expose] public section

/-!
# Lower bounds on the curvature of a mixed twist
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

variable {m : ℕ} {σ : Op (m+2)} {b t r C d e W y z u q : ℝ}
variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K : ℝ}

/-- The pure determinant supplies a common lower bound, without requiring
that the radius times the initial polarization grow. -/
theorem cubic_lower (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 K)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ k in atTop, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      d * (b*|s k|^3/particles (n k)) ≤
       Real.sqrt (determinant (n k) b (s k/particles (n k))) := by
  have hh : ∃ l : ℝ, 0 < l ∧ Tendsto (fun k =>
      determinant (n k) 1 (s k/particles (n k)) / weight (coordinate (n k) 1 (s k)))
      atTop (𝓝 l) := by
    by_cases hK : K = 0
    · subst K
      refine ⟨1,zero_lt_one,?_⟩
      simp only [weight_eq _ zero_le_one]
      exact ideal_early (p:=fun _ => 1) hn (Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩) ht
    have hr : Tendsto (fun k => radius (n k) 1) atTop atTop := by
      simp only [radius,one_mul]
      exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
        (Real.tendsto_sqrt_atTop.comp (particles_top hn))
    exact ideal_collapse (p:=fun _ => 1) hn (Eventually.of_forall fun _ => zero_lt_one) hr ht hK
  obtain ⟨l,hl,he⟩ := hh
  refine ⟨Real.sqrt (l/12),by positivity,?_⟩
  filter_upwards [he.eventually_const_lt (half_lt_self hl)] with k hk b hb hb'
  have hx := (lt_div_iff₀ (weight_pos _)).mp hk
  rw [weight_eq _ zero_le_one,Diffusive.cubic] at hx
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity),div_pow,mul_pow,←pow_mul,
    show (3:ℕ)*2=6 by rfl,Even.pow_abs (by decide : Even (6:ℕ)),determinant_split]
  have h₁ := pow_le_pow_left₀ hb hb' 2
  have h₂ := mul_le_mul_of_nonneg_left hx.le (sq_nonneg b)
  rw [show l/12 * (b^2*s k^6/particles (n k)^2) =
      b^2*(l/2 * (1+(1:ℝ)^2*s k^6/(6*particles (n k)^2))) - b^2*l/2 by
    have := size_pos (n k)
    field_simp
    ring]
  linarith only [h₁,h₂,mul_nonneg (sq_nonneg b) hl.le]

def fifth (m : ℕ) := (particles m)^(1/5:ℝ)

theorem fifth_one (m : ℕ) : 1 ≤ fifth m :=
  Real.one_le_rpow (by unfold particles; linarith only [Nat.cast_nonneg (α:=ℝ) m])
    (by norm_num)

theorem fifth_pos (m : ℕ) : 0 < fifth m := zero_lt_one.trans_le (fifth_one _)

theorem fifth_pow (m : ℕ) : fifth m ^ 5 = particles m := by
  rw [fifth,←Real.rpow_mul_natCast (size_pos _).le]
  norm_num

theorem fifth_two (m : ℕ) : fifth m ^ 2 = boundaryTime m := boundary_sq _

theorem fifth_root (m : ℕ) :
    fifth m ^ 2 * (particles m)^(1/10:ℝ) = Real.sqrt (particles m) := by
  rw [fifth_two,boundaryTime,←Real.rpow_add (size_pos _),Real.sqrt_eq_rpow]
  norm_num

theorem fifth_top (hn : Tendsto n atTop atTop) : Tendsto (fun k => fifth (n k)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp (particles_top hn)

theorem fifth_dominates (m : ℕ) : fifth m^2 ≤ Real.sqrt (particles m) := by
  rw [←fifth_root]
  exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow
    (by unfold particles; linarith only [Nat.cast_nonneg (α:=ℝ) m]) (by norm_num))

theorem high_curvature (hb : 0 < b) (hW : 1 ≤ W) (hl : b*W ≤ 1)
    (hq : 1 ≤ b*|t|/W) (hd : 0 < d) (hr : r*(b*W) ≤ d/2) :
    d/2*(b*|t|/W) + (|t|/W^2)*r ≤ d*(b*|t|^3/W^5) := by
  have hw := zero_lt_one.trans_le hW
  have ht : 1 ≤ |t|/W^2 := calc
    _ ≤ b*|t|/W := hq
    _ = (b*W)*(|t|/W^2) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hl
  have hd' := le_mul_of_one_le_right (by positivity : 0 ≤ d/2*(b*|t|/W))
    (show 1 ≤ (|t|/W^2)^2 by nlinarith only [ht])
  have hr' : r ≤ d/2*(b*|t|/W)*(|t|/W^2) := by
    apply le_of_mul_le_mul_right _ (show 0 < b*W by positivity)
    refine hr.trans ?_
    rw [show d/2*(b*|t|/W)*(|t|/W^2)*(b*W) = d/2*(b*|t|/W)^2 by field_simp]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith only [hq])
  calc
    _ ≤ d/2*(b*|t|/W)*(|t|/W^2)^2 + |t|/W^2 * (d/2*(b*|t|/W)*(|t|/W^2)) :=
      add_le_add hd' (mul_le_mul_of_nonneg_left hr' (by positivity))
    _ = d*(b*|t|/W)*(|t|/W^2)^2 := by ring
    _ = _ := by field_simp

end Squeezing.Polarization
