import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The tilted two-measurement estimate, in abstract form

The second half of the proof of thm:wall (ii) is an estimate on a finite
probability space.  Let `E` be the expectation for weights `p` (`wmean p`), and let `ℓ > 0`,
`B`, `J`, `S ≥ 0` be functions with

* the tilt identity `2μ E[ℓ B] = E[ℓ φ(2μB)]`, `φ(r) = e^{-r} - 1 + r` (eq:two-measurement,
  eq:two-measurement), where `φ(r) = r² h(r)/2` and `e^{-|r|} ≤ h(r) ≤ e^{|r|}` (`phi_lower`, `phi_upper`);
* `e^{-a - |μ| S} ≤ ℓ ≤ e^{|μ| S}` and `2|B| ≤ S`;
* `|B| ≤ b`, `E e^{sS} ≤ 2 e^{4 s² v}` for `s ≥ 0`, `E (B - J)² ≤ δ²`, `E ℓ² ≤ λ²`.

Then `E[ℓ J]/μ` lies between
`e^{-a - 2|μ|Y} ((√(E J²) - δ)₊² - 2 b² e^{-κY + 4κ²v}) - λδ/|μ|` and
`e^{2|μ|Y} (√(E J²) + δ)² + 2 b² e^{-κY + 4(2|μ|+κ)²v} + λδ/|μ|` for all `Y, κ ≥ 0`
(`tilt_lower`, `tilt_upper`).  This is the splitting according to `{S ≤ Y}` and `{S > Y}` of the
manuscript, with the indicator of `{S > Y}` bounded by `e^{κ(S - Y)}`.
-/
noncomputable section
open Finset Real
namespace Kpz.Experiment

/-! ### The function `φ(r) = e^{-r} - 1 + r` -/

/-- A function vanishing at `0` with non-negative derivative on `[0, ∞)` is non-negative there. -/
lemma nonneg_of_deriv_nonneg {g g' : ℝ → ℝ} (hg : ∀ s, HasDerivAt g (g' s) s) (h0 : g 0 = 0)
    (hpos : ∀ s, 0 ≤ s → 0 ≤ g' s) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => (hg s).differentiableAt.differentiableWithinAt) fun s hs => by
        rw [interior_Ici, Set.mem_Ioi] at hs
        rw [(hg s).deriv]
        exact hpos s hs.le
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  rwa [h0] at this

lemma exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - exp (-s))
      (-1 + s + exp (-s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-s) * -1) s := (hasDerivAt_neg s).exp
    have h2 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (0 - 1 + 2 * s ^ 1 * 1 / 2) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
        (((hasDerivAt_id s).pow 2).div_const 2)
    convert h2.sub h1 using 1
    ring
  have := nonneg_of_deriv_nonneg hd (by simp) (fun s _ => by
    linarith [add_one_le_exp (-s)]) hu
  linarith

lemma exp_sub_mul_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 ≤ (u - 1) * exp u + 1 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s - 1) * exp s + 1 - s ^ 2 / 2)
      (s * (exp s - 1)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (s - 1) * exp s) (1 * exp s + (s - 1) * exp s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (hasDerivAt_exp s)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * s ^ 1 * 1 / 2) s :=
      ((hasDerivAt_id s).pow 2).div_const 2
    convert (h1.add_const 1).sub h2 using 1
    ring
  have := nonneg_of_deriv_nonneg hd (by simp) (fun s hs =>
    mul_nonneg hs (by linarith [add_one_le_exp s])) hu
  linarith

lemma exp_quadratic_upper {x : ℝ} (hx : 0 ≤ x) : exp x - 1 - x ≤ x ^ 2 / 2 * exp x := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s ^ 2 / 2 - 1) * exp s + 1 + s)
      (1 - (1 - s - s ^ 2 / 2) * exp s) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - 1) (2 * s ^ 1 * 1 / 2) s :=
      (((hasDerivAt_id s).pow 2).div_const 2).sub_const 1
    have h1 : HasDerivAt (fun s : ℝ => (s ^ 2 / 2 - 1) * exp s + 1 + s)
        (2 * s ^ 1 * 1 / 2 * exp s + (s ^ 2 / 2 - 1) * exp s + 1) s :=
      ((h2.mul (hasDerivAt_exp s)).add_const 1).add (hasDerivAt_id s)
    convert h1 using 1
    ring
  have := nonneg_of_deriv_nonneg hd (by simp) (fun s hs => by
    have h1 : 1 - s - s ^ 2 / 2 ≤ exp (-s) := by nlinarith [add_one_le_exp (-s), sq_nonneg s]
    have h2 : exp (-s) * exp s = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos s, mul_le_mul_of_nonneg_right h1 (exp_pos s).le]) hx
  linarith

/-- `φ(r) ≥ (r²/2) e^{-|r|}`. -/
lemma phi_lower (r : ℝ) : r ^ 2 / 2 * exp (-|r|) ≤ exp (-r) - 1 + r := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]
    have h1 := exp_sub_mul_exp h
    have h2 : exp (-r) * exp r = 1 := by rw [← exp_add]; simp
    have h3 : 0 < exp (-r) := exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]
  · rw [abs_of_nonpos h, neg_neg]
    have hx : 0 ≤ -r := by linarith
    have h1 := quadratic_le_exp_of_nonneg hx
    have h2 : exp r ≤ 1 := exp_le_one_iff.2 h
    nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ r ^ 2 / 2)]

/-- `φ(r) ≤ (r²/2) e^{|r|}`. -/
lemma phi_upper (r : ℝ) : exp (-r) - 1 + r ≤ r ^ 2 / 2 * exp |r| := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]
    have h1 := exp_neg_le_quadratic h
    have h2 : 1 ≤ exp r := one_le_exp h
    nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ r ^ 2 / 2)]
  · rw [abs_of_nonpos h]
    have hx : 0 ≤ -r := by linarith
    have h1 := exp_quadratic_upper hx
    have e : (-r) ^ 2 = r ^ 2 := by ring
    rw [e] at h1
    linarith

/-! ### Weighted means on a finite set -/

section Mean
variable {α : Type*} [Fintype α]

/-- The mean of `f` for the weights `p`. -/
def wmean (p f : α → ℝ) : ℝ := ∑ a, p a * f a

variable {p : α → ℝ}

lemma wmean_mono (hp : ∀ a, 0 ≤ p a) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    wmean p f ≤ wmean p g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hp a)

lemma wmean_nonneg (hp : ∀ a, 0 ≤ p a) {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ wmean p f :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (h a)

lemma wmean_add (f g : α → ℝ) : wmean p (fun a => f a + g a) = wmean p f + wmean p g := by
  unfold wmean
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma wmean_sub (f g : α → ℝ) : wmean p (fun a => f a - g a) = wmean p f - wmean p g := by
  unfold wmean
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma wmean_const_mul (c : ℝ) (f : α → ℝ) : wmean p (fun a => c * f a) = c * wmean p f := by
  unfold wmean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma wmean_const (hsum : ∑ a, p a = 1) (c : ℝ) : wmean p (fun _ => c) = c := by
  unfold wmean
  rw [← Finset.sum_mul, hsum, one_mul]

/-- The Cauchy--Schwarz inequality. -/
lemma wmean_mul_sq_le (hp : ∀ a, 0 ≤ p a) (f g : α → ℝ) :
    wmean p (fun a => f a * g a) ^ 2 ≤ wmean p (fun a => f a ^ 2) * wmean p (fun a => g a ^ 2) := by
  have key : ∀ s : ℝ, 0 ≤ wmean p (fun a => f a ^ 2) * (s * s) +
      (-(2 * wmean p (fun a => f a * g a))) * s + wmean p (fun a => g a ^ 2) := by
    intro s
    have h : 0 ≤ wmean p (fun a => (s * f a - g a) ^ 2) := wmean_nonneg hp fun a => sq_nonneg _
    have e : wmean p (fun a => (s * f a - g a) ^ 2) = wmean p (fun a => f a ^ 2) * (s * s) +
        (-(2 * wmean p (fun a => f a * g a))) * s + wmean p (fun a => g a ^ 2) := by
      unfold wmean
      rw [Finset.sum_mul, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [← e]
    exact h
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith

lemma abs_wmean_mul_le (hp : ∀ a, 0 ≤ p a) (f g : α → ℝ) :
    |wmean p (fun a => f a * g a)| ≤
      Real.sqrt (wmean p fun a => f a ^ 2) * Real.sqrt (wmean p fun a => g a ^ 2) := by
  rw [← Real.sqrt_mul (wmean_nonneg hp fun a => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (wmean_mul_sq_le hp f g)

/-- Minkowski's inequality in `L²`. -/
lemma sqrt_wmean_add_sq_le (hp : ∀ a, 0 ≤ p a) (f g : α → ℝ) :
    Real.sqrt (wmean p fun a => (f a + g a) ^ 2) ≤
      Real.sqrt (wmean p fun a => f a ^ 2) + Real.sqrt (wmean p fun a => g a ^ 2) := by
  have hf := wmean_nonneg hp (f := fun a => f a ^ 2) fun a => sq_nonneg _
  have hg := wmean_nonneg hp (f := fun a => g a ^ 2) fun a => sq_nonneg _
  rw [show Real.sqrt (wmean p fun a => f a ^ 2) + Real.sqrt (wmean p fun a => g a ^ 2) =
    Real.sqrt ((Real.sqrt (wmean p fun a => f a ^ 2) + Real.sqrt (wmean p fun a => g a ^ 2)) ^ 2)
    from (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  have e : (wmean p fun a => (f a + g a) ^ 2) = wmean p (fun a => f a ^ 2) +
      2 * wmean p (fun a => f a * g a) + wmean p (fun a => g a ^ 2) := by
    rw [← wmean_const_mul, ← wmean_add, ← wmean_add]
    unfold wmean
    exact Finset.sum_congr rfl fun a _ => by ring
  have h := abs_wmean_mul_le hp f g
  rw [e, add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]
  nlinarith [le_abs_self (wmean p fun a => f a * g a)]

end Mean

/-! ### The estimate -/

section Estimate
variable {α : Type*} [Fintype α] {p ℓ B J S : α → ℝ} {μ a b v δ lam : ℝ}

/-- Upper bound for the second moment of `B = J + (B - J)`. -/
lemma wmean_sq_upper (hp : ∀ x, 0 ≤ p x) (hδ : wmean p (fun x => (B x - J x) ^ 2) ≤ δ ^ 2)
    (hδ0 : 0 ≤ δ) :
    wmean p (fun x => B x ^ 2) ≤ (Real.sqrt (wmean p fun x => J x ^ 2) + δ) ^ 2 := by
  have h1 := sqrt_wmean_add_sq_le hp J (fun x => B x - J x)
  have e : (fun x => (J x + (B x - J x)) ^ 2) = fun x => B x ^ 2 := by
    funext x; ring_nf
  rw [e] at h1
  have h2 : Real.sqrt (wmean p fun x => (B x - J x) ^ 2) ≤ δ := by
    rw [← Real.sqrt_sq hδ0]; exact Real.sqrt_le_sqrt hδ
  have h3 : Real.sqrt (wmean p fun x => B x ^ 2) ≤ Real.sqrt (wmean p fun x => J x ^ 2) + δ := by
    linarith
  have h4 := wmean_nonneg hp (f := fun x => B x ^ 2) fun x => sq_nonneg _
  calc wmean p (fun x => B x ^ 2) = Real.sqrt (wmean p fun x => B x ^ 2) ^ 2 :=
        (Real.sq_sqrt h4).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2

/-- Lower bound for the second moment of `B`. -/
lemma wmean_sq_lower (hp : ∀ x, 0 ≤ p x) (hδ : wmean p (fun x => (B x - J x) ^ 2) ≤ δ ^ 2)
    (hδ0 : 0 ≤ δ) :
    (max (Real.sqrt (wmean p fun x => J x ^ 2) - δ) 0) ^ 2 ≤ wmean p (fun x => B x ^ 2) := by
  have h1 := sqrt_wmean_add_sq_le hp B (fun x => J x - B x)
  have e : (fun x => (B x + (J x - B x)) ^ 2) = fun x => J x ^ 2 := by
    funext x; ring_nf
  have e' : (fun x => (J x - B x) ^ 2) = fun x => (B x - J x) ^ 2 := by
    funext x; ring
  rw [e, e'] at h1
  have h2 : Real.sqrt (wmean p fun x => (B x - J x) ^ 2) ≤ δ := by
    rw [← Real.sqrt_sq hδ0]; exact Real.sqrt_le_sqrt hδ
  have h4 := wmean_nonneg hp (f := fun x => B x ^ 2) fun x => sq_nonneg _
  have h3 : max (Real.sqrt (wmean p fun x => J x ^ 2) - δ) 0 ≤
      Real.sqrt (wmean p fun x => B x ^ 2) := max_le (by linarith) (Real.sqrt_nonneg _)
  calc (max (Real.sqrt (wmean p fun x => J x ^ 2) - δ) 0) ^ 2
      ≤ Real.sqrt (wmean p fun x => B x ^ 2) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h3 2
    _ = _ := Real.sq_sqrt h4

/-- The tilt identity gives `E[ℓ B]/μ` as a weighted second moment of `B`, up to the factors
`e^{±2|μB|}`. -/
lemma tilt_sandwich (hp : ∀ x, 0 ≤ p x) (hμ : μ ≠ 0) (hℓ : ∀ x, 0 ≤ ℓ x)
    (htilt : 2 * μ * wmean p (fun x => ℓ x * B x) =
      wmean p (fun x => ℓ x * (exp (-(2 * μ * B x)) - 1 + 2 * μ * B x))) :
    wmean p (fun x => ℓ x * (B x ^ 2 * exp (-|2 * μ * B x|))) ≤ wmean p (fun x => ℓ x * B x) / μ ∧
      wmean p (fun x => ℓ x * B x) / μ ≤ wmean p (fun x => ℓ x * (B x ^ 2 * exp |2 * μ * B x|)) := by
  have hμ2 : 0 < 2 * μ ^ 2 := by positivity
  have e : wmean p (fun x => ℓ x * B x) / μ =
      wmean p (fun x => ℓ x * (exp (-(2 * μ * B x)) - 1 + 2 * μ * B x)) / (2 * μ ^ 2) := by
    rw [← htilt]
    field_simp
  rw [e]
  constructor
  · rw [le_div_iff₀' hμ2, ← wmean_const_mul]
    refine wmean_mono hp fun x => ?_
    have h := mul_le_mul_of_nonneg_left (phi_lower (2 * μ * B x)) (hℓ x)
    refine le_trans (le_of_eq ?_) h
    ring
  · rw [div_le_iff₀' hμ2, ← wmean_const_mul]
    refine wmean_mono hp fun x => ?_
    have h := mul_le_mul_of_nonneg_left (phi_upper (2 * μ * B x)) (hℓ x)
    refine le_trans h (le_of_eq ?_)
    ring

/-- Replacing `B` by `J` under the tilted mean costs `λδ/|μ|`. -/
lemma tilt_error (hp : ∀ x, 0 ≤ p x) (hδ : wmean p (fun x => (B x - J x) ^ 2) ≤ δ ^ 2)
    (hδ0 : 0 ≤ δ) (hlam : wmean p (fun x => ℓ x ^ 2) ≤ lam ^ 2) (hlam0 : 0 ≤ lam) :
    |wmean p (fun x => ℓ x * B x) / μ - wmean p (fun x => ℓ x * J x) / μ| ≤ lam * δ / |μ| := by
  have h1 := abs_wmean_mul_le hp ℓ (fun x => B x - J x)
  have h2 : Real.sqrt (wmean p fun x => ℓ x ^ 2) ≤ lam := by
    rw [← Real.sqrt_sq hlam0]; exact Real.sqrt_le_sqrt hlam
  have h3 : Real.sqrt (wmean p fun x => (B x - J x) ^ 2) ≤ δ := by
    rw [← Real.sqrt_sq hδ0]; exact Real.sqrt_le_sqrt hδ
  have e : wmean p (fun x => ℓ x * B x) / μ - wmean p (fun x => ℓ x * J x) / μ =
      wmean p (fun x => ℓ x * (B x - J x)) / μ := by
    rw [← sub_div, ← wmean_sub]
    congr 2
    funext x
    ring
  rw [e, abs_div]
  have h4 : |wmean p (fun x => ℓ x * (B x - J x))| ≤ lam * δ :=
    h1.trans (mul_le_mul h2 h3 (Real.sqrt_nonneg _) hlam0)
  gcongr

/-- **Upper bound** of the tilted estimate. -/
theorem tilt_upper (hp : ∀ x, 0 ≤ p x) (hμ : μ ≠ 0) (hℓ : ∀ x, 0 ≤ ℓ x)
    (htilt : 2 * μ * wmean p (fun x => ℓ x * B x) =
      wmean p (fun x => ℓ x * (exp (-(2 * μ * B x)) - 1 + 2 * μ * B x)))
    (hℓu : ∀ x, ℓ x ≤ exp (|μ| * S x)) (hBS : ∀ x, 2 * |B x| ≤ S x) (hBb : ∀ x, |B x| ≤ b)
    (hS : ∀ s : ℝ, 0 ≤ s → wmean p (fun x => exp (s * S x)) ≤ 2 * exp (4 * s ^ 2 * v))
    (hδ : wmean p (fun x => (B x - J x) ^ 2) ≤ δ ^ 2) (hδ0 : 0 ≤ δ)
    (hlam : wmean p (fun x => ℓ x ^ 2) ≤ lam ^ 2) (hlam0 : 0 ≤ lam)
    {Y κ : ℝ} (hκ : 0 ≤ κ) :
    wmean p (fun x => ℓ x * J x) / μ ≤
      exp (2 * |μ| * Y) * (Real.sqrt (wmean p fun x => J x ^ 2) + δ) ^ 2 +
        b ^ 2 * (exp (-(κ * Y)) * (2 * exp (4 * (2 * |μ| + κ) ^ 2 * v))) + lam * δ / |μ| := by
  have hμa : 0 ≤ |μ| := abs_nonneg μ
  have herr := (abs_le.1 (tilt_error (μ := μ) hp hδ hδ0 hlam hlam0)).1
  have hs := (tilt_sandwich hp hμ hℓ htilt).2
  have hpt : ∀ x, ℓ x * (B x ^ 2 * exp |2 * μ * B x|) ≤
      exp (2 * |μ| * Y) * B x ^ 2 + b ^ 2 * exp (-(κ * Y)) * exp ((2 * |μ| + κ) * S x) := by
    intro x
    have hB2 : B x ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBb x) 2
    have h1 : ℓ x * (B x ^ 2 * exp |2 * μ * B x|) ≤ B x ^ 2 * exp (2 * |μ| * S x) := by
      have h2 : exp |2 * μ * B x| ≤ exp (|μ| * S x) := by
        apply exp_le_exp.2
        rw [abs_mul, abs_mul, abs_two]
        nlinarith [mul_le_mul_of_nonneg_left (hBS x) hμa]
      have h3 : exp (2 * |μ| * S x) = exp (|μ| * S x) * exp (|μ| * S x) := by
        rw [← exp_add]; congr 1; ring
      rw [h3]
      calc ℓ x * (B x ^ 2 * exp |2 * μ * B x|)
          ≤ exp (|μ| * S x) * (B x ^ 2 * exp (|μ| * S x)) :=
            mul_le_mul (hℓu x) (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
              (by positivity) (exp_pos _).le
        _ = _ := by ring
    refine h1.trans ?_
    rcases le_or_gt (S x) Y with h | h
    · have h4 : exp (2 * |μ| * S x) ≤ exp (2 * |μ| * Y) :=
        exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h hμa])
      have h5 : 0 ≤ b ^ 2 * exp (-(κ * Y)) * exp ((2 * |μ| + κ) * S x) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (B x))]
    · have h6 : exp (2 * |μ| * S x) ≤ exp (-(κ * Y)) * exp ((2 * |μ| + κ) * S x) := by
        rw [← exp_add]
        apply exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left h.le hκ]
      have h7 : 0 ≤ exp (2 * |μ| * Y) * B x ^ 2 := by positivity
      have h8 : B x ^ 2 * exp (2 * |μ| * S x) ≤
          b ^ 2 * (exp (-(κ * Y)) * exp ((2 * |μ| + κ) * S x)) :=
        mul_le_mul hB2 h6 (exp_pos _).le (sq_nonneg _)
      linarith
  have h9 : wmean p (fun x => ℓ x * (B x ^ 2 * exp |2 * μ * B x|)) ≤
      exp (2 * |μ| * Y) * wmean p (fun x => B x ^ 2) +
        b ^ 2 * exp (-(κ * Y)) * wmean p (fun x => exp ((2 * |μ| + κ) * S x)) := by
    rw [← wmean_const_mul, ← wmean_const_mul, ← wmean_add]
    exact wmean_mono hp hpt
  have h10 := wmean_sq_upper hp hδ hδ0
  have h11 := hS (2 * |μ| + κ) (by positivity)
  have h12 : exp (2 * |μ| * Y) * wmean p (fun x => B x ^ 2) ≤
      exp (2 * |μ| * Y) * (Real.sqrt (wmean p fun x => J x ^ 2) + δ) ^ 2 :=
    mul_le_mul_of_nonneg_left h10 (exp_pos _).le
  have h13 : b ^ 2 * exp (-(κ * Y)) * wmean p (fun x => exp ((2 * |μ| + κ) * S x)) ≤
      b ^ 2 * (exp (-(κ * Y)) * (2 * exp (4 * (2 * |μ| + κ) ^ 2 * v))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h11 (exp_pos _).le) (sq_nonneg _)
  linarith

/-- **Lower bound** of the tilted estimate. -/
theorem tilt_lower (hp : ∀ x, 0 ≤ p x) (hμ : μ ≠ 0) (hℓ : ∀ x, 0 ≤ ℓ x)
    (htilt : 2 * μ * wmean p (fun x => ℓ x * B x) =
      wmean p (fun x => ℓ x * (exp (-(2 * μ * B x)) - 1 + 2 * μ * B x)))
    (hℓl : ∀ x, exp (-a - |μ| * S x) ≤ ℓ x) (hBS : ∀ x, 2 * |B x| ≤ S x) (hBb : ∀ x, |B x| ≤ b)
    (hS : ∀ s : ℝ, 0 ≤ s → wmean p (fun x => exp (s * S x)) ≤ 2 * exp (4 * s ^ 2 * v))
    (hδ : wmean p (fun x => (B x - J x) ^ 2) ≤ δ ^ 2) (hδ0 : 0 ≤ δ)
    (hlam : wmean p (fun x => ℓ x ^ 2) ≤ lam ^ 2) (hlam0 : 0 ≤ lam)
    {Y κ : ℝ} (hκ : 0 ≤ κ) :
    exp (-a - 2 * |μ| * Y) * ((max (Real.sqrt (wmean p fun x => J x ^ 2) - δ) 0) ^ 2 -
        b ^ 2 * (exp (-(κ * Y)) * (2 * exp (4 * κ ^ 2 * v)))) - lam * δ / |μ| ≤
      wmean p (fun x => ℓ x * J x) / μ := by
  have hμa : 0 ≤ |μ| := abs_nonneg μ
  have herr := (abs_le.1 (tilt_error (μ := μ) hp hδ hδ0 hlam hlam0)).2
  have hs := (tilt_sandwich hp hμ hℓ htilt).1
  have hpt : ∀ x, exp (-a - 2 * |μ| * Y) *
      (B x ^ 2 - b ^ 2 * exp (-(κ * Y)) * exp (κ * S x)) ≤
        ℓ x * (B x ^ 2 * exp (-|2 * μ * B x|)) := by
    intro x
    have hB2 : B x ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBb x) 2
    have h1 : exp (-a - 2 * |μ| * S x) * B x ^ 2 ≤ ℓ x * (B x ^ 2 * exp (-|2 * μ * B x|)) := by
      have h2 : exp (-(|μ| * S x)) ≤ exp (-|2 * μ * B x|) := by
        apply exp_le_exp.2
        rw [abs_mul, abs_mul, abs_two]
        nlinarith [mul_le_mul_of_nonneg_left (hBS x) hμa]
      have h3 : exp (-a - 2 * |μ| * S x) = exp (-a - |μ| * S x) * exp (-(|μ| * S x)) := by
        rw [← exp_add]; congr 1; ring
      rw [h3]
      calc exp (-a - |μ| * S x) * exp (-(|μ| * S x)) * B x ^ 2
          = exp (-a - |μ| * S x) * (B x ^ 2 * exp (-(|μ| * S x))) := by ring
        _ ≤ ℓ x * (B x ^ 2 * exp (-|2 * μ * B x|)) :=
            mul_le_mul (hℓl x) (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
              (by positivity) (hℓ x)
    refine le_trans ?_ h1
    rcases le_or_gt (S x) Y with h | h
    · have h4 : exp (-a - 2 * |μ| * Y) ≤ exp (-a - 2 * |μ| * S x) :=
        exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h hμa])
      have h5 : 0 ≤ exp (-a - 2 * |μ| * Y) * (b ^ 2 * exp (-(κ * Y)) * exp (κ * S x)) := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (B x))]
    · have h6 : 1 ≤ exp (-(κ * Y)) * exp (κ * S x) := by
        rw [← exp_add]
        apply one_le_exp
        nlinarith [mul_le_mul_of_nonneg_left h.le hκ]
      have h7 : 0 ≤ exp (-a - 2 * |μ| * S x) * B x ^ 2 := by positivity
      have h8 : B x ^ 2 - b ^ 2 * exp (-(κ * Y)) * exp (κ * S x) ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg b)]
      have h9 : exp (-a - 2 * |μ| * Y) * (B x ^ 2 - b ^ 2 * exp (-(κ * Y)) * exp (κ * S x)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h8
      linarith
  have h9 : exp (-a - 2 * |μ| * Y) * (wmean p (fun x => B x ^ 2) -
      b ^ 2 * exp (-(κ * Y)) * wmean p (fun x => exp (κ * S x))) ≤
        wmean p (fun x => ℓ x * (B x ^ 2 * exp (-|2 * μ * B x|))) := by
    rw [← wmean_const_mul, ← wmean_sub, ← wmean_const_mul]
    exact wmean_mono hp hpt
  have h10 := wmean_sq_lower hp hδ hδ0
  have h11 := hS κ hκ
  have h13 : b ^ 2 * exp (-(κ * Y)) * wmean p (fun x => exp (κ * S x)) ≤
      b ^ 2 * (exp (-(κ * Y)) * (2 * exp (4 * κ ^ 2 * v))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h11 (exp_pos _).le) (sq_nonneg _)
  have h14 : exp (-a - 2 * |μ| * Y) * ((max (Real.sqrt (wmean p fun x => J x ^ 2) - δ) 0) ^ 2 -
      b ^ 2 * (exp (-(κ * Y)) * (2 * exp (4 * κ ^ 2 * v)))) ≤
        exp (-a - 2 * |μ| * Y) * (wmean p (fun x => B x ^ 2) -
          b ^ 2 * exp (-(κ * Y)) * wmean p (fun x => exp (κ * S x))) :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  linarith

end Estimate

end Kpz.Experiment
