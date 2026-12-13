module

public import Quench.Thermal.Towers.Growth

/-!
# Converting the counting estimate to weighted moments

The counting estimate is imposed on the original coefficients.
Multiplication by the same gamma ratio in each coordinate gives the
weights in the transition equations. Two mixed moments needed for the
upper family then follow from a single count by the larger level.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

variable {ν : Matrix} {o : Offsets} {f g : ℕ → ℝ} {a b u v : ℝ}

theorem ordered_self (f : ℕ → ℝ) : ordered f f = tensor f f := by
  funext i j
  rcases le_total i j with h|h
  · rw [ordered_symm,ordered_eq _ _ h,tensor,mul_comm]
  rw [ordered_eq _ _ h,tensor]

theorem Positive.ordered (hn : Positive ν) (hs : FiniteTest ν (radial v))
    (hf : Power f a) (hg : Power g b) (ha : a ≤ -v) (hab : a+b ≤ -v) :
    FiniteTest ν (ordered f g) := by
  obtain ⟨A,hA,h1⟩ := hf.upper
  obtain ⟨B,hB,h2⟩ := hg.upper
  refine hn.mono (hs.const_mul (A*B))
    (fun _ _ => (mul_pos (hf.pos _) (hg.pos _)).le) fun i j => ?_
  refine (mul_le_mul (h1 _) (h2 _) (hg.pos _).le ((hf.pos _).le.trans (h1 _))).trans ?_
  rw [mul_mul_mul_comm A _ B]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos hA hB).le
  rcases le_total b 0 with h|h
  · have hh := rpow_le_rpow_of_exponent_le (one_le_J (min i j)) h
    rw [rpow_zero] at hh
    exact (mul_le_of_le_one_right (rpow_pos_of_pos (J_pos _) _).le hh).trans
      (rpow_le_rpow_of_exponent_le (one_le_J _) ha)
  have hh := rpow_le_rpow (J_pos (min i j)).le
    (J_mono.monotone (min_le_max (a := i) (b := j))) h
  exact (mul_le_mul_of_nonneg_left hh (rpow_pos_of_pos (J_pos _) _).le).trans <| by
    rw [← rpow_add (J_pos _)]
    exact rpow_le_rpow_of_exponent_le (one_le_J _) hab

namespace Offsets

def weight (o : Offsets) (ν : Matrix) (i j : ℕ) := o.ell i * ν i j * o.ell j

theorem weight_positive (o : Offsets) (hν : Positive ν) : Positive (o.weight ν) := by
  refine ⟨fun i j => mul_nonneg (mul_nonneg (o.ell_power.pos i).le (hν.nonneg i j))
    (o.ell_power.pos j).le,fun i j => ?_⟩
  rw [weight,weight,hν.symm]
  ring

theorem weight_ordered (o : Offsets) (hν : Positive ν) (hs : FiniteTest ν (radial v))
    (hf : Power f a) (hg : Power g b) (ha : -o.p+a ≤ -v) (hab : -o.p+a+(-o.p+b) ≤ -v) :
    FiniteTest (o.weight ν) (ordered f g) := by
  have ht := hν.ordered hs (o.ell_power.mul hf) (o.ell_power.mul hg) ha hab
  refine ht.summable.congr fun p => ?_
  rcases le_total p.1 p.2 with h|h
  · rw [term,term,ordered_symm,ordered_symm f g,ordered_eq _ _ h,ordered_eq f g h,weight]
    ring
  rw [term,term,ordered_eq _ _ h,ordered_eq f g h,weight]
  ring

theorem weight_moment (o : Offsets) (hν : Positive ν) (hs : FiniteTest ν (radial v))
    (ha : o.Strip a) (ha' : a ≤ 0) (hv : v < o.p-a) : Moment (o.weight ν) (o.v a) := by
  unfold Moment
  rw [← ordered_self]
  exact o.weight_ordered hν hs (o.v_power ha) (o.v_power ha)
    (by linarith) (by linarith [o.p_pos])

def coeffs (o : Offsets) := R (2*o.α) 1

theorem law_factor (o : Offsets) (i : ℕ) :
    o.law i = o.ell i * o.coeffs i / ∑' j, o.stationary j := by
  have hi := G_pos o.B_mem.1 i
  have hj := G_pos zero_lt_one i
  rw [law,stationary,ell,coeffs]
  unfold R
  field_simp

theorem unweight {A : ℝ} (h : ∀ i j, o.weight ν i j = o.law i * o.law j * A) (i j : ℕ) :
    ν i j = A / (∑' k, o.stationary k)^2 * o.coeffs i * o.coeffs j := by
  have hh := h i j
  rw [weight,o.law_factor,o.law_factor] at hh
  apply mul_left_cancel₀ (o.ell_power.pos i).ne'
  apply mul_right_cancel₀ (o.ell_power.pos j).ne'
  rw [hh]
  ring

theorem vanish (h : ∀ i j, o.weight ν i j = 0) (i j : ℕ) : ν i j = 0 := by
  have hh := h i j
  simpa only [weight,mul_eq_zero,(o.ell_power.pos i).ne',(o.ell_power.pos j).ne',
    false_or,or_false] using hh

end Offsets

end Quench.Tower
end
