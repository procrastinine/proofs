import Kpz.ThermalOrder.Outer

/-!
# Slowly varying weights

The weights of the positions may be moved across the cutoffs at the cost of their Euclidean change. The remaining products are estimated by their operator norms.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H : Obs d (n+1)} {β C κ : ℝ} {l L R : ℕ} {b Φ Δ : ℝ} {F : ℤ → ℂ}

/-- The total decrease is one, summed over the first position. -/
theorem drop_sum' {t : ℕ} (hR : 0 < R) {y : ℤ} (hy : t+R ≤ y+1) (hy' : y ≤ n+1) : ∑ x ∈ box n, drop (cutoff R t) (y-x) = 1 := by
  have h₁ := drop_sum (R:=R) (t:=t) hR (n:=n) (x:=n-y) (by omega) (by omega)
  rw [← h₁]
  refine sum_nbij' (fun x => n-x) (fun x => n-x) (fun x hx => ?_) (fun x hx => ?_) (fun x _ => by ring) (fun x _ => by ring) (fun x _ => by congr 1; ring)
  all_goals
    have := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩

namespace Window
variable (w : Window H β C κ l L R F Φ Δ)
include w

theorem step_bound (y : ℤ) {r : ℕ} (hr : r ≤ 2*R) : ‖F (y-r)-F y‖ ≤ ∑ t ∈ range (2*R), ‖F (y-t)-F (y-t-1)‖ := by
  have h : F (y-r)-F y = -∑ t ∈ range r, (F (y-t)-F (y-t-1)) := by
    have k := sum_range_sub' (fun t : ℕ => F (y-t)) r
    have e : ∑ t ∈ range r, (F (y-t)-F (y-t-1)) = ∑ t ∈ range r, (F (y-(t:ℕ))-F (y-((t+1:ℕ):ℤ))) := sum_congr rfl fun t _ => by
      congr 2
      push_cast
      ring
    rw [e,k]
    simp
  rw [h,norm_neg]
  exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg (range_mono hr) fun _ _ _ => norm_nonneg _)

/-- The weights hardly change under an average over distances up to `2R`. -/
theorem smear_weight : √(∑ y ∈ box n, ‖∑ x ∈ box n, F x*drop (cutoff R R) (y-x)-F y‖^2) ≤ 10*R*Δ := by
  have hR := w.R_pos
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hR₁ : (1:ℝ) ≤ R := by exact_mod_cast hR
  let S (y : ℤ) := ∑ t ∈ range (2*R), ‖F (y-t)-F (y-t-1)‖
  have hS (y : ℤ) : 0 ≤ S y := sum_nonneg fun _ _ => norm_nonneg _
  have h₁ (y : ℤ) (hy : y ∈ box n) : ‖∑ x ∈ box n, F x*drop (cutoff R R) (y-x)-F y‖ ≤ 5*S y := by
    have hy' := mem_Icc.mp hy
    by_cases h₀ : 2*(R:ℤ) ≤ y
    · have he : ∑ x ∈ box n, F x*drop (cutoff R R) (y-x)-F y = ∑ x ∈ box n, (F x-F y)*drop (cutoff R R) (y-x) := by
        simp only [sub_mul,sum_sub_distrib,← mul_sum]
        rw [drop_sum' hR (by omega) (by omega),mul_one]
      rw [he]
      refine (window_sum (q:=2*R) (t:=S y*(R:ℝ)⁻¹) _ y (fun x => ?_) fun x hx => ?_).trans ?_
      · by_cases hd : drop (cutoff R R) (y-x) = 0
        · rw [hd,mul_zero,norm_zero]
          exact mul_nonneg (hS y) (by positivity)
        · have hs := drop_support hR hd
          rw [norm_mul]
          refine mul_le_mul ?_ (drop_norm R R _) (norm_nonneg _) (hS y)
          have := w.step_bound y (r:=(y-x).toNat) (by omega)
          rwa [show y-((y-x).toNat:ℤ) = x by omega] at this
      · have hs := drop_support hR (right_ne_zero_of_mul hx)
        rw [abs_sub_comm,abs_of_nonneg (by omega)]
        push_cast
        omega
      · push_cast
        calc _ = ((2*(2*(R:ℝ))+1)*(R:ℝ)⁻¹)*S y := by ring
          _ ≤ 5*S y := by
            refine mul_le_mul_of_nonneg_right ?_ (hS y)
            rw [← div_eq_mul_inv,div_le_iff₀ hR']
            linarith
    · have h₂ : F y = 0 := by_contra fun h => by have := w.room y h; omega
      have h₃ : ∑ x ∈ box n, F x*drop (cutoff R R) (y-x) = 0 := sum_eq_zero fun x _ => by
        by_contra h
        have := w.room x (left_ne_zero_of_mul h)
        have := drop_support hR (right_ne_zero_of_mul h)
        omega
      rw [h₂,h₃,sub_zero,norm_zero]
      exact mul_nonneg (by norm_num) (hS y)
  have h₂ (y : ℤ) : (S y)^2 ≤ (2*R)*∑ t ∈ range (2*R), ‖F (y-t)-F (y-t-1)‖^2 := by
    have := sq_sum_le_card_mul_sum_sq (s:=range (2*R)) (f:=fun t : ℕ => ‖F (y-t)-F (y-t-1)‖)
    rwa [card_range,Nat.cast_mul,Nat.cast_ofNat] at this
  have h₃ (t : ℕ) : ∑ y ∈ box n, ‖F (y-t)-F (y-t-1)‖^2 ≤ Δ^2 := by
    have := w.slow ((box n).image fun y => y-t)
    rwa [sum_image fun a _ b _ h => by simpa using h] at this
  refine Real.sqrt_le_iff.mpr ⟨by have := w.nonneg; positivity,?_⟩
  calc _ ≤ ∑ y ∈ box n, 25*(S y)^2 := sum_le_sum fun y hy => by
        have := pow_le_pow_left₀ (norm_nonneg _) (h₁ y hy) 2
        rwa [mul_pow,show (5:ℝ)^2 = 25 by norm_num] at this
    _ ≤ ∑ y ∈ box n, 25*((2*R)*∑ t ∈ range (2*R), ‖F (y-t)-F (y-t-1)‖^2) := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h₂ y) (by norm_num)
    _ = 50*R*∑ t ∈ range (2*R), ∑ y ∈ box n, ‖F (y-t)-F (y-t-1)‖^2 := by
      rw [sum_comm (s:=range (2*R)),mul_sum]
      exact sum_congr rfl fun y _ => by ring
    _ ≤ 50*R*∑ t ∈ range (2*R), Δ^2 := mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => h₃ t) (by positivity)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      push_cast
      ring

theorem smear {A : ℤ → Obs d (n+1)} (hA : Field H β l b A) (hb : 0 < b) :
    deviation H β (∑ x ∈ box n, ∑ y ∈ box n, (F x*drop (cutoff R R) (y-x))•A y-∑ y ∈ box n, F y•A y) ≤ 40*C*b*(R^3*Δ) := by
  have hC := w.rates.one_le
  have hR : (1:ℝ) ≤ R := by exact_mod_cast w.R_pos
  have hl : (l:ℝ)+1 ≤ R := by
    have : l+1 ≤ R := by have := w.wide; have := w.separate; omega
    exact_mod_cast this
  have hΔ := w.nonneg
  have he : ∑ x ∈ box n, ∑ y ∈ box n, (F x*drop (cutoff R R) (y-x))•A y-∑ y ∈ box n, F y•A y = ∑ y ∈ box n, (∑ x ∈ box n, F x*drop (cutoff R R) (y-x)-F y)•A y := by
    rw [sum_comm]
    simp only [sub_smul,sum_smul,sum_sub_distrib]
  rw [he]
  refine (w.rates.locals hA.near hb hA.norm (box n) _).trans ((mul_le_mul_of_nonneg_left w.smear_weight (by positivity)).trans ?_)
  calc _ ≤ 4*C*R*b*(10*R*Δ)*R := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) hb.le) (by positivity)).trans ?_
        exact le_mul_of_one_le_right (by positivity) hR
    _ = _ := by ring

variable {J : Type} [Fintype J] {c : J → ℂ} {u : ℤ → Obs d (n+1)} {A B : J → ℤ → Obs d (n+1)} {D : ℤ → Obs d (n+1)}

/-- An estimate by operator norms. -/
theorem crude (hb : 1 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) (hu : ∀ x : ℤ, Near l x (u x)) (hu' : ∀ x, ‖u x‖ ≤ b) (hA : ∀ i, Field H β l b (A i))
    (hB : ∀ i, Field H β l b (B i)) (hD : Field H β l b D) (a : ℤ → ℂ) {s : ℤ} (hs : |s| ≤ 1) :
    deviation H β (∑ x ∈ box n, a x•sym (centered H β (mixed c u (positive (cutoff R R)) A B x)) (around (cutoff R (3*R)) D (x-s))) ≤
      432*C*(1+5*Fintype.card J)*b^4*(R^3*√(∑ x ∈ box n, ‖a x‖^2)) := by
  have hH := w.rates.herm
  have hC := w.rates.one_le
  have hR : (1:ℝ) ≤ R := by exact_mod_cast w.R_pos
  have hb₀ : 0 < b := by linarith
  have hl : (l:ℝ)+2 ≤ R := by
    have : l+2 ≤ R := by have := w.wide; have := w.separate; omega
    exact_mod_cast this
  have hf (r : ℤ) (h : positive (cutoff R R) r ≠ 0) : |r| ≤ (2*R:ℕ) := by
    have := positive_support h
    rw [abs_of_nonneg (by omega)]
    push_cast
    omega
  have hg (r : ℤ) (h : cutoff R (3*R) r ≠ 0) : |r| ≤ (4*R:ℕ) := by
    by_contra hc
    exact h (cutoff_zero (by push_cast at hc ⊢; omega))
  have k₁ (x : ℤ) : Near ((5*R:ℕ):ℝ) x (sym (centered H β (mixed c u (positive (cutoff R R)) A B x)) (around (cutoff R (3*R)) D (x-s))) := by
    refine Near.sym (((mixed_near hu (fun i => (hA i).near) (fun i => (hB i).near) hf x).centered H β).mono (by push_cast; linarith)) ?_
    refine (around_near hD.near hg (x-s)).move ?_
    have : |(((x-s:ℤ):ℝ))-x| ≤ 1 := by
      push_cast
      rw [sub_sub_cancel_left,abs_neg]
      exact_mod_cast hs
    push_cast at this ⊢
    linarith
  have k₂ (x : ℤ) : ‖sym (centered H β (mixed c u (positive (cutoff R R)) A B x)) (around (cutoff R (3*R)) D (x-s))‖ ≤ 18*(1+5*Fintype.card J)*b^4*R^2 := by
    have h₁ := (centered_norm (β:=β) hH _).trans (mul_le_mul_of_nonneg_left (mixed_norm (u:=u) (A:=A) (B:=B) hb₀.le hc hu' (fun i => (hA i).norm) (fun i => (hB i).norm) (positive_norm R R) hf x) (by norm_num : (0:ℝ) ≤ 2))
    have h₂ := around_norm hD.norm (cutoff_norm R (3*R)) hg (x-s)
    have h₃ : 2*(b+Fintype.card J*((2*(2*R:ℕ)+1)*b^3)) ≤ 2*(1+5*Fintype.card J)*b^3*R := by
      have e₁ : b ≤ b^3*R := (le_self_pow₀ hb (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hR)
      have e₂ : (2*((2*R:ℕ):ℝ)+1)*b^3 ≤ 5*(b^3*R) := by
        push_cast
        nlinarith [pow_pos hb₀ 3]
      have e₃ := mul_le_mul_of_nonneg_left e₂ (Nat.cast_nonneg (α:=ℝ) (Fintype.card J))
      calc _ ≤ 2*(b^3*R+Fintype.card J*(5*(b^3*R))) := by linarith
        _ = _ := by ring
    have h₄ : (2*((4*R:ℕ):ℝ)+1)*b ≤ 9*R*b := by
      refine mul_le_mul_of_nonneg_right ?_ hb₀.le
      push_cast
      linarith
    calc _ ≤ 2*(1+5*Fintype.card J)*b^3*R*(9*R*b) := (sym_norm _ _).trans (mul_le_mul (h₁.trans h₃) (h₂.trans h₄) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  refine (w.rates.locals k₁ (by positivity) k₂ (box n) a).trans ?_
  calc _ ≤ 4*C*(6*R)*(18*(1+5*Fintype.card J)*b^4*R^2)*√(∑ x ∈ box n, ‖a x‖^2) := by
        gcongr
        push_cast
        linarith
    _ = _ := by ring

end Window
end Kpz.ThermalOrder
