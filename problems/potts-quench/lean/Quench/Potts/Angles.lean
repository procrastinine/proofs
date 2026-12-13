module

public import Quench.Potts.Exchange
public import Mathlib.Tactic.Positivity

/-!
# The critical weights

The angles of the two bonds at each site are complementary. A common shift of
angles satisfies the algebraic exchange relation, including its rational limit
for four colours.
-/

@[expose] public section
noncomputable section

open Real
namespace Quench.Potts

def angle (l x : ℝ) : ℝ :=
  if l = 0 then x / (2 * (1 - x))
  else sin (l * x) / (2 * cos l * sin (l * (1 - x)))

theorem angle_rational (x : ℝ) : angle 0 x = x / (2 * (1 - x)) := by simp [angle]

theorem step_rational {x t : ℝ} (hx : x < 1) (ht : t < 1) (hxt : x + t < 1) :
    Step 4 (angle 0 t) (angle 0 x) (angle 0 (x + t)) := by
  simp only [Step, angle_rational]
  have h₁ : 1 - x ≠ 0 := by linarith
  have h₂ : 1 - t ≠ 0 := by linarith
  have h₃ : 1 - (x + t) ≠ 0 := by linarith
  field_simp
  ring

private theorem det_sin (l x t : ℝ) :
    sin (x+t) * sin (l-x) - sin x * sin (l-(x+t)) = sin t * sin l := by
  rw [show l - (x + t) = (l - x) - t by ring, sin_sub (l-x), sin_add x]
  conv_rhs => rw [show l = (l-x) + x by ring, sin_add]
  ring

private theorem product_sin (a b x : ℝ) :
    sin (a+x) * sin (b-x) + sin x * sin ((a-b)+x) = sin a * sin b := by
  rw [sin_add, sin_sub, sin_add, sin_sub, cos_sub]
  linear_combination sin a * sin b * sin_sq_add_cos_sq x

private theorem num_sin (l x t : ℝ) :
    sin (l-x) * sin (l-(x+t)) + (2*cos l) * sin x * sin (l-(x+t)) +
      sin x * sin (x+t) = sin l * sin (l-t) := by
  have h := product_sin l (l-t) x
  rw [show l - t - x = l - (x+t) by ring, show l - (l-t) + x = x+t by ring] at h
  have h' : sin (l+x) = sin (l-x) + (2*cos l) * sin x := by
    rw [sin_add, sin_sub]
    ring
  rw [h'] at h
  linear_combination h

private theorem step_trig {l x t : ℝ} (hl : 0 < l) (h : l < π/2)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hxt : x + t < 1) :
    Step ((2 * cos l)^2) (angle l t) (angle l x) (angle l (x + t)) := by
  have hc := cos_pos_of_mem_Ioo (show l ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith, h⟩)
  have hden (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) : 0 < sin (l - l * r) :=
    sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have h₁ := hden x hx (by linarith)
  have h₂ := hden t ht (by linarith)
  have h₃ := hden (x+t) (by linarith) hxt
  have hn := num_sin l (l*x) (l*t)
  have hd := det_sin l (l*x) (l*t)
  have he (r : ℝ) : l-l*r = l*(1-r) := by ring
  rw [he] at h₁ h₂ h₃
  simp only [← mul_add, he] at hn hd
  unfold Step
  simp only [angle, ite_eq_right hl.ne']
  field_simp
  linear_combination sin (l*(1-t)) * hd - sin (l*t) * hn

theorem step_angle {l x t : ℝ} (hl : 0 ≤ l) (h : l < π/2)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hxt : x + t < 1) :
    Step ((2 * cos l)^2) (angle l t) (angle l x) (angle l (x + t)) := by
  rcases hl.eq_or_lt with h0 | h0
  · subst l
    rw [cos_zero, mul_one, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact step_rational (by linarith) (by linarith) hxt
  · exact step_trig h0 h hx ht hxt

theorem angle_nonneg {l x : ℝ} (hl : 0 ≤ l) (h : l < π/2) (hx : 0 ≤ x) (hx' : x < 1) :
    0 ≤ angle l x := by
  unfold angle
  split
  · exact div_nonneg hx (by linarith)
  · have hc := cos_pos_of_mem_Ioo (show l ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith, h⟩)
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))
      (mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)))

theorem complementary {l x : ℝ} (hl : 0 ≤ l) (h : l < π/2)
    (hx : 0 < x) (hx' : x < 1) :
    (2 * cos l)^2 * angle l x * angle l (1-x) = 1 := by
  rcases hl.eq_or_lt with h0 | h0
  · subst l
    have h1 : 0 < 1-x := by linarith
    simp only [angle_rational, cos_zero, mul_one, sub_sub_cancel]
    field_simp
  · have hc := cos_pos_of_mem_Ioo (show l ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith, h⟩)
    have h1 : 0 < sin (l*x) := sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    have h2 : 0 < sin (l*(1-x)) := sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    simp only [angle, ite_eq_right h0.ne', sub_sub_cancel]
    field_simp

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

/-- The physical inhomogeneous colour transfer. -/
def angleRow (s : Equiv.Perm J) (l : ℝ) (u v : J → ℝ) :
    Matrix (J → C) (J → C) ℝ := row s (angle l ∘ u) (angle l ∘ v)

theorem exchange_angles (s : Equiv.Perm J) {l t : ℝ}
    (hq : q C = (2 * cos l)^2) (hl : 0 ≤ l) (h : l < π/2)
    (ht : 0 ≤ t) (ht' : t < 1) {u v : J → ℝ}
    (hu : ∀ i, 0 ≤ u i ∧ u i + t < 1)
    (hv : ∀ i, 0 ≤ v i ∧ v i + t < 1) :
    (angleRow s l (fun i => v i + t) (fun i => u (s i) + t) * angleRow s l u v :
        Matrix (J → C) (J → C) ℝ) =
      angleRow s l v (u ∘ s) * angleRow s l (fun i => u i + t) (fun i => v i + t) := by
  exact exchange s (u' := fun i => angle l (u i + t)) (v' := fun i => angle l (v i + t))
    (u := angle l ∘ u) (v := angle l ∘ v) (angle_nonneg hl h ht ht')
    (fun i => hq.symm ▸ step_angle hl h (hu i).1 ht (hu i).2)
    (fun i => hq.symm ▸ step_angle hl h (hv i).1 ht (hv i).2)

end Quench.Potts
end
