import Kpz.YangianCorrected.Schedule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Products at the shifted rapidities of a spin register

Each doublet interacts with the physical interval at a spectral
parameter shifted by at most half the width of the register. The norm
of the entire product is bounded independently of the width. If the
zeroth and first coefficients agree, the products differ by an explicit
multiple of the reciprocal width. Compression to a symmetric tensor
subspace can only improve the estimates.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Doublet
open Filter Topology Metric Real

variable {ι A : Type*} [NormedRing A] [NormOneClass A]

def shifted (s : ℕ) (c a : ℂ) := a / ((s:ℂ) * Complex.I - c * a)

private theorem denominator {s : ℕ} {c a : ℂ} (hc : ‖c‖ ≤ (s:ℝ)/2)
    (ha : ‖a‖ ≤ 1) : (s:ℝ) / 2 ≤ ‖(s:ℂ) * Complex.I - c * a‖ := by
  have h := norm_sub_norm_le ((s:ℂ) * Complex.I) (c*a)
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_I,mul_one] at h
  linarith [mul_le_of_le_one_right (norm_nonneg c) ha]

theorem norm_shifted {s : ℕ} (hs : 0 < s) {c a : ℂ} (hc : ‖c‖ ≤ (s:ℝ)/2)
    (ha : ‖a‖ ≤ 1) : ‖shifted s c a‖ ≤ 2 * ‖a‖ / s := by
  rw [shifted,norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (denominator hc ha)).trans_eq
    (by ring)

theorem differentiable_shifted {s : ℕ} (hs : 0 < s) {c : ℂ} (hc : ‖c‖ ≤ (s:ℝ)/2) :
    DifferentiableOn ℂ (shifted s c) (ball 0 1) := by
  intro a ha
  rw [mem_ball,dist_zero_right] at ha
  have hn := norm_pos_iff.mp ((by positivity : (0:ℝ) < s/2).trans_le (denominator hc ha.le))
  unfold shifted
  have hd : DifferentiableAt ℂ (fun t => (s:ℂ) * Complex.I - c*t) a := by fun_prop
  exact (differentiableAt_id.div hd hn).differentiableWithinAt

private theorem close_prod (l : List ι) {F : ι → A} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, ‖F i - 1‖ ≤ ε) :
    ‖(l.map F).prod - 1‖ ≤ (1+ε)^l.length - 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons]
    have hi : ‖F i‖ ≤ 1 + ε := by
      linarith [norm_le_norm_sub_add (F i) 1,h i,norm_one (α:=A)]
    rw [show F i * (l.map F).prod - 1 = F i * ((l.map F).prod - 1) + (F i - 1) by
      rw [mul_sub,mul_one]; abel]
    refine (norm_add_le ..).trans (le_trans (add_le_add
      ((norm_mul_le ..).trans (mul_le_mul hi ih (norm_nonneg _) (by positivity))) (h i)) ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

private theorem norm_prod_of_close (l : List ι) {F : ι → A} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, ‖F i - 1‖ ≤ ε) :
    ‖(l.map F).prod‖ ≤ (1+ε)^l.length := by
  linarith [close_prod l hε h,norm_one (α:=A),norm_le_norm_sub_add (l.map F).prod 1]

private theorem diff_prod (l : List ι) {F G : ι → A} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hf : ∀ i, ‖F i - 1‖ ≤ ε) (hg : ∀ i, ‖G i - 1‖ ≤ ε) (h : ∀ i, ‖F i - G i‖ ≤ δ) :
    ‖(l.map F).prod - (l.map G).prod‖ ≤ l.length * δ * (1+ε)^l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add_one]
    have hi : ‖F i‖ ≤ 1 + ε := by
      linarith [norm_le_norm_sub_add (F i) 1,hf i,norm_one (α:=A)]
    rw [show F i * (l.map F).prod - G i * (l.map G).prod =
        F i * ((l.map F).prod - (l.map G).prod) + (F i - G i) * (l.map G).prod by
      rw [mul_sub,sub_mul]; abel]
    refine (norm_add_le ..).trans (le_trans (add_le_add
      ((norm_mul_le ..).trans (mul_le_mul hi ih (norm_nonneg _) (by positivity)))
      ((norm_mul_le ..).trans (mul_le_mul (h i) (norm_prod_of_close l hε hg)
        (norm_nonneg _) hδ))) ?_)
    rw [pow_succ]
    linarith only [show 0 ≤ δ * (1+ε)^l.length * ε by positivity]

variable [NormedAlgebra ℂ A] {s : ℕ}

def fuse (M : Fin s → ℕ → A) (c : Fin s → ℂ) (m : ℕ) (a : ℂ) :=
  ((List.finRange s).map fun i => trunc (M i) m (shifted s (c i) a)).prod

omit [NormOneClass A] in
theorem differentiable_fuse (M : Fin s → ℕ → A) {c : Fin s → ℂ} (m : ℕ) (hs : 0 < s)
    (hc : ∀ i, ‖c i‖ ≤ (s:ℝ)/2) : DifferentiableOn ℂ (fuse M c m) (ball 0 1) := by
  unfold fuse
  generalize List.finRange s = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons]
    apply DifferentiableOn.mul _ ih
    unfold trunc
    exact DifferentiableOn.fun_sum (fun n _ =>
      ((differentiable_shifted hs (hc i)).pow n).smul_const (M i n))

structure Controlled (M : Fin s → ℕ → A) (c : Fin s → ℂ) (m : ℕ) (D R : ℝ) : Prop where
  size : 0 < s
  constant : 1 ≤ D
  perturbation : 1 ≤ R
  shifts : ∀ i, ‖c i‖ ≤ (s:ℝ)/2
  budget : ∀ x : ℂ, ‖x‖ ≤ 2 / s → admissible D R m x
  initial : ∀ i, M i 0 = 1
  bound : ∀ i n, ‖M i n‖ ≤ majorant D R n

variable {M N : Fin s → ℕ → A} {c : Fin s → ℂ} {m : ℕ} {D R : ℝ} {a : ℂ}

omit [NormOneClass A] [NormedAlgebra ℂ A] in
theorem Controlled.admissible_shift (h : Controlled M c m D R) (ha : ‖a‖ ≤ 1)
    (i : Fin s) : admissible D R m (shifted s (c i) a) := by
  apply h.budget
  exact (norm_shifted h.size (h.shifts i) ha).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

omit [NormOneClass A] in
theorem Controlled.near_one (h : Controlled M c m D R) (ha : ‖a‖ ≤ 1)
    (i : Fin s) : ‖trunc (M i) m (shifted s (c i) a) - 1‖ ≤ 4 * D * ‖a‖ / s := by
  have ht := (h.admissible_shift ha i).first h.constant h.perturbation (h.bound i)
  have hd := zero_le_one.trans h.constant
  rw [h.initial] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left
    (norm_shifted h.size (h.shifts i) ha) (by positivity)).trans_eq (by ring))

private theorem uniform_power (hs : 0 < s) (hx : 0 ≤ D) :
    (1 + D / s)^s ≤ Real.exp D := by
  calc
    _ ≤ (Real.exp (D / s))^s := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp (D / s)]
    _ = _ := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity : (s:ℝ) ≠ 0)]

theorem Controlled.uniform (h : Controlled M c m D R) (ha : ‖a‖ ≤ 1) :
    ‖fuse M c m a - 1‖ ≤ Real.exp (4 * D * ‖a‖) - 1 := by
  have hd := zero_le_one.trans h.constant
  have ht := close_prod (List.finRange s) (by positivity) (h.near_one ha)
  rw [List.length_finRange] at ht
  exact ht.trans (sub_le_sub (uniform_power h.size (by positivity)) le_rfl)

theorem Controlled.difference (h : Controlled M c m D R) (g : Controlled N c m D R)
    (hm : 1 ≤ m) (h₁ : ∀ i, M i 1 = N i 1) (ha : ‖a‖ ≤ 1) :
    ‖fuse M c m a - fuse N c m a‖ ≤
      256 * D^2 * R * ‖a‖^2 * Real.exp (4 * D * ‖a‖) / s := by
  have hd := zero_le_one.trans h.constant
  have hr := zero_le_one.trans h.perturbation
  have hs : (0 : ℝ) < s := by exact_mod_cast h.size
  have he (i : Fin s) : ‖trunc (M i) m (shifted s (c i) a) -
      trunc (N i) m (shifted s (c i) a)‖ ≤ 256 * D^2 * R * ‖a‖^2 / (s:ℝ)^2 := by
    have ht := (h.admissible_shift ha i).second h.constant h.perturbation (h.bound i) hm
    have hu := (g.admissible_shift ha i).second g.constant g.perturbation (g.bound i) hm
    rw [h.initial,h₁] at ht
    rw [g.initial] at hu
    have hq := (norm_sub_le ..).trans (add_le_add ht hu)
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at hq
    apply hq.trans
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_shifted h.size (h.shifts i) ha) 2)
      (by positivity)) (by positivity)).trans_eq ?_
    ring
  have ht := diff_prod (List.finRange s) (by positivity) (by positivity)
    (h.near_one ha) (g.near_one ha) he
  rw [List.length_finRange] at ht
  refine ht.trans (le_trans (mul_le_mul_of_nonneg_left
    (uniform_power h.size (by positivity)) (by positivity)) ?_)
  exact le_of_eq (by field_simp)

theorem eventually_controlled (p : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ t : ℕ in atTop, ∀ {B : Type*} [NormedRing B]
      (F : Fin t → ℕ → B) (v : Fin t → ℂ) {U : ℝ}, 1 ≤ U → U ≤ Real.sqrt t →
      (∀ i, ‖v i‖ ≤ (t:ℝ)/2) → (∀ i, F i 0 = 1) →
      (∀ i n, ‖F i n‖ ≤ majorant D U n) →
      Controlled F v (order p t) D U := by
  filter_upwards [eventual_admissible hD p,eventually_ge_atTop 1] with t ht ht₀
  intro B _ F v U hU hu hv h₀ hF
  refine ⟨ht₀,hD,hU,hv,?_,h₀,hF⟩
  intro x hx
  have hd := zero_le_one.trans hD
  refine le_trans ?_ (ht x hx)
  gcongr

end Doublet
end Kpz.Yangian.Corrected
