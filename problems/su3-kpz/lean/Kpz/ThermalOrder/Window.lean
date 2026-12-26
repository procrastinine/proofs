import Kpz.ThermalOrder.FarThird

/-!
# The four parts of the time derivative

The estimates are uniform in the length of the chain. A window fixes the separation scale `L`, the size `R` of the cutoffs and the weights of the positions.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.ThermalState Kpz.ThermalTransport
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {H : Obs d (n+1)} {β C κ : ℝ} {A B D : ℤ → Obs d (n+1)} {l L R : ℕ} {b Φ Δ : ℝ} {F : ℤ → ℂ}

/-- An exponentially small quantity, with a power of the length of the chain. -/
def tail (κ : ℝ) (l n L : ℕ) : ℝ := (n+3)^3*Real.exp (-(κ*((L:ℝ)/4-2*l)))

/-- The scales and the weights of the positions. -/
structure Window (H : Obs d (n+1)) (β C κ : ℝ) (l L R : ℕ) (F : ℤ → ℂ) (Φ Δ : ℝ) : Prop where
  rates : Rates H β C κ
  separate : 8*l < L
  wide : 200*L ≤ R
  tiny : tail κ l n L ≤ 1
  weight : ∀ x, ‖F x‖ ≤ 1
  room : ∀ x, F x ≠ 0 → 5*(R:ℤ) ≤ x ∧ x+5*R ≤ n
  total : ∑ x ∈ box n, ‖F x‖^2 ≤ Φ
  nonneg : 0 ≤ Δ
  slow : ∀ s : Finset ℤ, ∑ x ∈ s, ‖F x-F (x-1)‖^2 ≤ Δ^2

/-- The size of all errors. -/
def error (κ : ℝ) (l n L R : ℕ) (Φ Δ : ℝ) : ℝ := L^3*√(Φ/R)+tail κ l n L+R^3*Δ

theorem tail_pos (κ : ℝ) (l n L : ℕ) : 0 < tail κ l n L := by
  unfold tail
  positivity

omit [NeZero d] in
theorem middle_bound {K y : ℝ} (hL : 1 ≤ L) (hy : 0 ≤ y) (hl : l+1 ≤ 2*L) (hC : 1 ≤ C) (hb : 0 ≤ b) (hK : 0 ≤ K) :
    16*C*((l+L:ℕ)+1)^2*(L*b^3)*√(Φ*(7*y))+2*(n+3)^2*(K*tail κ l n L/(n+3)^2)*b+(n+3)^3*(C*b^2*Real.exp (-(κ*((L:ℝ)/4-2*l))))*b ≤ (500*C*b^3+2*K*b)*(L^3*√(Φ*y)+tail κ l n L) := by
  have ht := tail_pos κ l n L
  have hl' : (l:ℝ)+1 ≤ 2*L := by exact_mod_cast hl
  have h₁ : √(Φ*(7*y)) ≤ 3*√(Φ*y) := by
    rw [show Φ*(7*y) = 7*(Φ*y) by ring,Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h₂ : (((l+L:ℕ):ℝ)+1)^2 ≤ (3*L)^2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    push_cast
    linarith
  have h₃ : 16*C*((l+L:ℕ)+1)^2*(L*b^3)*√(Φ*(7*y)) ≤ 500*C*b^3*(L^3*√(Φ*y)) := by
    calc _ ≤ 16*C*(3*L)^2*(L*b^3)*(3*√(Φ*y)) := by gcongr
      _ = 432*C*b^3*(L^3*√(Φ*y)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have h₄ : 2*(n+3)^2*(K*tail κ l n L/(n+3)^2)*b = 2*K*b*tail κ l n L := by field_simp
  have h₅ : (n+3)^3*(C*b^2*Real.exp (-(κ*((L:ℝ)/4-2*l))))*b = C*b^3*tail κ l n L := by
    unfold tail
    ring
  rw [h₄,h₅]
  have h₆ : 0 ≤ L^3*√(Φ*y) := by positivity
  have h₇ : 0 ≤ C*b^3 := by positivity
  have h₈ : 0 ≤ 2*K*b := by positivity
  nlinarith [mul_nonneg h₇ ht.le,mul_nonneg h₈ h₆]

omit [NeZero d] in
theorem middle_size {K : ℝ} (hL : 1 ≤ L) (hl : l+1 ≤ 2*L) (hC : 1 ≤ C) (hb : 0 ≤ b) (hK : 0 ≤ K) :
    16*C*((l+L:ℕ)+1)^2*(L*b^3)*√(Φ*(7/R))+2*(n+3)^2*(K*tail κ l n L/(n+3)^2)*b+(n+3)^3*(C*b^2*Real.exp (-(κ*((L:ℝ)/4-2*l))))*b ≤ (500*C*b^3+2*K*b)*(L^3*√(Φ/R)+tail κ l n L) := by
  have := middle_bound (n:=n) (κ:=κ) (Φ:=Φ) (y:=(R:ℝ)⁻¹) hL (by positivity) hl hC hb hK
  simpa only [div_eq_mul_inv] using this

namespace Window
variable (w : Window H β C κ l L R F Φ Δ)
include w

theorem L_one : 1 ≤ L := by have := w.separate; omega

theorem R_pos : 0 < R := by have := w.wide; have := w.L_one; omega

theorem sum_nonneg' : 0 ≤ Φ := (sum_nonneg fun _ _ => sq_nonneg _).trans w.total

/-- Every exponential weight in the estimates is bounded by the smallest separation. -/
theorem exponential {s : ℝ} (hs : (L:ℝ)/4-2*l ≤ s) {m : ℕ} (hm : m ≤ 3) : (n+3)^m*Real.exp (-(κ*s)) ≤ tail κ l n L := by
  have := w.rates.pos
  unfold tail
  refine mul_le_mul (pow_le_pow_right₀ (by linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]) hm) (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hs this.le))) (Real.exp_pos _).le (by positivity)

theorem exponential_one {s : ℝ} (hs : (L:ℝ)/4-2*l ≤ s) {m : ℕ} (hm : m ≤ 3) : (n+3)^m*Real.exp (-(κ*s)) ≤ 1 := (w.exponential hs hm).trans w.tiny

theorem pair_mean (hA : Field H β l b A) (hB : Field H β l b B) (hb : 0 ≤ b) {x y : ℤ} (h : 2*(L:ℤ) ≤ |y-x|) :
    ‖gibbs H β (A x*B y)‖ ≤ C*b^2*Real.exp (-(κ*((L:ℝ)/4-2*l))) := by
  have hs : 8*(l:ℝ) < L := by exact_mod_cast w.separate
  have h' : 2*(L:ℝ) ≤ |(x:ℝ)-y| := by
    rw [abs_sub_comm]
    exact_mod_cast h
  have hC := w.rates.one_le
  have hκ := w.rates.pos
  have hl : (0:ℝ) ≤ l := Nat.cast_nonneg l
  refine (far_mean w.rates hA hB hb (by linarith)).trans ?_
  calc _ = C*b^2*Real.exp (-(κ*(|(x:ℝ)-y|-2*l))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) hκ.le))) (by positivity)

/-- The third charge near a pair of separation about `R`. -/
theorem middle (hA : Field H β l b A) (hB : Field H β l b B) (hD : Field H β l b D) (hb : 1 ≤ b) (a : ℤ → ℂ) (ha : ∀ r, ‖a r‖ ≤ (R:ℝ)⁻¹) (hs : ∀ r, a r ≠ 0 → R ≤ r ∧ r ≤ 2*R+1)
    {K : ℝ} (hK : 0 ≤ K) {u v : ℂ} (hu : ∀ x : ℤ, R ≤ x → x+R ≤ n → ‖gibbs H β (merge L A D x)-u‖ ≤ K*tail κ l n L/(n+3)^2)
    (hv : ∀ x : ℤ, R ≤ x → x+R ≤ n → ‖gibbs H β (merge L B D x)-v‖ ≤ K*tail κ l n L/(n+3)^2) :
    deviation H β (∑ x ∈ box n, F x•sym (row a A B x-gibbs H β (row a A B x)•1) (around (cutoff R (3*R)) D x)-cubic L F (fun r s => a r*cutoff R (3*R) s) A B D-
      ∑ x ∈ box n, ∑ y ∈ box n, (F x*a (y-x))•(u•B y+v•A x)) ≤ (500*C*b^3+2*K*b)*(L^3*√(Φ/R)+tail κ l n L) := by
  have hC := w.rates.one_le
  have hL := w.L_one
  have hR := w.R_pos
  have hw := w.wide
  have hlL := w.separate
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hl : 8*(l:ℝ) < L := by exact_mod_cast hlL
  have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg l
  have hn : (0:ℝ) < n+3 := by positivity
  have ht := tail_pos κ l n L
  have hsa (r : ℤ) (h : a r ≠ 0) : |r| = r := abs_of_nonneg (by have := hs r h; omega)
  have k := contract_bound (n:=n) w.rates hA hB hD hb (by omega) F a (cutoff R (3*R)) 1 w.weight (fun r => (ha r).trans (inv_le_one_of_one_le₀ hR')) (cutoff_norm R (3*R))
    (fun r h => by rw [hsa r h]; have := hs r h; omega) (fun r h s hsr => cutoff_one hR (by
      have h₁ := hs r h
      rcases hsr with h₂ | h₂
      · push_cast; omega
      · have h₃ : |s| ≤ |s-r|+|r| := by simpa using abs_add_le (s-r) r
        rw [hsa r h] at h₃
        push_cast
        omega)) (S:=18*L) (by push_cast; linarith) (fun r h => by
      have h₁ := hs r h
      have : (18*L:ℤ) ≤ |r| := by rw [hsa r h]; omega
      exact_mod_cast this) (w.exponential_one (by push_cast; linarith) (by norm_num)) (α:=7/R) (fun x => by
      refine (square_sum (n:=n) a (M:=2*R+1) ha (fun r h => by rw [hsa r h]; have := hs r h; push_cast; omega) x).trans ?_
      push_cast
      rw [inv_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith) (by positivity) w.total (τ:=C*b^2*Real.exp (-(κ*((L:ℝ)/4-2*l)))) (σ:=K*tail κ l n L/(n+3)^2) (by positivity) (by positivity)
      (fun x y h => w.pair_mean hA hB (by linarith) (by rw [hsa _ h]; have := hs _ h; omega))
      (fun x h => hu x (by have := w.room x h; omega) (by have := w.room x h; omega))
      (fun x y h h' => hv y (by have := w.room x h; have := hs _ h'; omega) (by have := w.room x h; have := hs _ h'; omega))
  rw [one_smul] at k
  rw [norm_one,one_mul] at k
  exact k.trans (middle_size w.L_one (by have := w.separate; omega) hC (by linarith) hK)

end Window
end Kpz.ThermalOrder
