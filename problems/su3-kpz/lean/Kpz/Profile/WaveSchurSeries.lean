module

public import Kpz.Profile.WaveSchurPainleve
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The two Laurent families and the kernel series

Starting with the circle weight, the transfer matrices define both
families on the punctured plane. The scalar Schur estimates control
them on every compact annulus and give normal convergence of the
series for the kernel. A finite identity expresses each partial
sum on the diagonal as a single product.
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace Kpz.Profile.Schur

def radius (a : ℕ → ℝ) (i : ℕ) := Real.sqrt (1 - a (i+1)^2)

def weight (x : ℝ) (z : ℂ) := Complex.exp (-(x:ℂ) * (z^2 + z⁻¹^2) / 2)

/-- The constant `c` is the degree-zero normalization. -/
def pair (a : ℕ → ℝ) (x c : ℝ) (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (c * weight x z, z⁻¹ * (c * weight x z))
  | n+1 =>
    let v := pair a x c z n
    ((z*v.1 + a (n+1)*v.2) / radius a n, (a (n+1)*v.1 + z⁻¹*v.2) / radius a n)

def g (a : ℕ → ℝ) (x c : ℝ) (z : ℂ) (i : ℕ) := (pair a x c z i).1
def j (a : ℕ → ℝ) (x c : ℝ) (z : ℂ) (i : ℕ) := (pair a x c z i).2

def term (a : ℕ → ℝ) (x c : ℝ) (z w : ℂ) (i : ℕ) :=
  (a i:ℂ)*g a x c z i*g a x c w i + (a (i+1):ℂ)*j a x c z i*j a x c w i

def kernel (a : ℕ → ℝ) (x c : ℝ) (z w : ℂ) := ∑' i, term a x c z w i

theorem reversal (a : ℕ → ℝ) (x c : ℝ) {z : ℂ} (hz : z ≠ 0) (i : ℕ) :
    j a x c z i = z⁻¹ * g a x c z⁻¹ i := by
  have hw : weight x z⁻¹ = weight x z := by simp [weight,add_comm]
  have h : ∀ i, j a x c z i = z⁻¹ * g a x c z⁻¹ i ∧ g a x c z i = z⁻¹ * j a x c z⁻¹ i := by
    intro n
    induction n with
    | zero => simp [g,j,pair,hw,← mul_assoc,hz]
    | succ n ih =>
      unfold j g at ih ⊢
      simp only [pair,ih.1,ih.2,inv_inv]
      constructor <;> ring
  exact (h i).1

namespace ScalarFlow

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}

include h

theorem radius_lower (hx : 0 ≤ x) (i : ℕ) :
    Real.exp (-2*x) ≤ radius (b x) i := by
  rw [radius,Real.le_sqrt (Real.exp_pos _).le (h.factor hx _).1,
    sq,← Real.exp_add,show -2*x+-2*x=-4*x by ring]
  exact h.gap hx i

theorem radius_pos (hx : 0 ≤ x) (i : ℕ) : 0 < radius (b x) i :=
  (Real.exp_pos _).trans_le (h.radius_lower hx i)

theorem upper (hx : 0 ≤ x) (c : ℝ) (z : ℂ) (i : ℕ) :
    z * g (b x) x c z i = radius (b x) i * g (b x) x c z (i+1) -
      b x (i+1) * j (b x) x c z i := by
  have hr : (radius (b x) i : ℂ) ≠ 0 := by exact_mod_cast (h.radius_pos hx i).ne'
  simp [g,j,pair,mul_div_cancel₀ _ hr]

theorem lower (hx : 0 ≤ x) (c : ℝ) {z : ℂ} (hz : z ≠ 0) (i : ℕ) :
    z * j (b x) x c z (i+1) = b x (i+1) * g (b x) x c z (i+1) +
      radius (b x) i * j (b x) x c z i := by
  have hr : (radius (b x) i : ℂ) ≠ 0 := by exact_mod_cast (h.radius_pos hx i).ne'
  have he : (radius (b x) i : ℂ)^2 = 1 - (b x (i+1):ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (h.factor hx (i+1)).1
  simp only [j,g,pair]
  field_simp
  linear_combination -(pair (b x) x c z i).2 * he

theorem partial_sum (hx : 0 ≤ x) (c : ℝ) (z : ℂ) {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), term (b x) x c z w i =
      radius (b x) n * g (b x) x c z (n+1) * j (b x) x c w n +
        (w-z) * ∑ i ∈ Finset.range (n+1), g (b x) x c z i * j (b x) x c w i := by
  induction n with
  | zero =>
    have he : w * j (b x) x c w 0 = g (b x) x c w 0 := by simp [g,j,pair,← mul_assoc,hw]
    simp only [Nat.zero_add,Finset.range_one, Finset.sum_singleton, term, h.boundary x hx,Complex.ofReal_one]
    linear_combination j (b x) x c w 0 * h.upper hx c z 0 - g (b x) x c z 0 * he
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ _ (n+1),term]
    linear_combination j (b x) x c w (n+1) * h.upper hx c z (n+1) -
      g (b x) x c z (n+1) * h.lower hx c hw n

theorem partial_diagonal (hx : 0 ≤ x) (c : ℝ) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), term (b x) x c z z i =
      radius (b x) n * g (b x) x c z (n+1) * j (b x) x c z n := by
  simpa using h.partial_sum hx c z hz n

end ScalarFlow

def annulus (R : ℝ) := {z : ℂ | ‖z‖ ≤ R ∧ ‖z⁻¹‖ ≤ R}

lemma weight_bound {x R : ℝ} (hx : 0 ≤ x) {z : ℂ} (hz : z ∈ annulus R) :
    ‖weight x z‖ ≤ Real.exp (x * R^2) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,
    Complex.norm_ofNat]
  have h : ‖z^2 + z⁻¹^2‖ ≤ R^2 + R^2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow,norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz.1 2)
      (pow_le_pow_left₀ (norm_nonneg _) hz.2 2)
  linarith [mul_le_mul_of_nonneg_left h hx]

namespace ScalarFlow

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x R : ℝ}

include h

private lemma growth_step (hx : 0 ≤ x) {A : ℝ} (i : ℕ)
    {z v w : ℂ} (hz : ‖z‖ ≤ R) (hv : ‖v‖ ≤ A) (hw : ‖w‖ ≤ A) :
    ‖(z*v + b x (i+1)*w) / radius (b x) i‖ ≤ A * ((R+1) * Real.exp (2*x)) := by
  rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h.radius_pos hx i)]
  have hb : ‖z*v + b x (i+1)*w‖ ≤ (R+1)*A := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,add_mul]
    exact add_le_add (mul_le_mul hz hv (norm_nonneg _) ((norm_nonneg _).trans hz))
      (mul_le_mul (h.bounded x hx (i+1)) hw (norm_nonneg _) zero_le_one)
  have hd := div_le_div₀ (le_trans (norm_nonneg _) hb) hb (Real.exp_pos _) (h.radius_lower hx i)
  rw [neg_mul,Real.exp_neg,div_inv_eq_mul] at hd
  exact hd.trans_eq (by ring)

theorem growth (hx : 0 ≤ x) (hR : 1 ≤ R) (c : ℝ) {z : ℂ} (hz : z ∈ annulus R)
    (i : ℕ) :
    let A := |c| * Real.exp (x*R^2) * R
    let T := (R+1) * Real.exp (2*x)
    ‖g (b x) x c z i‖ ≤ A*T^i ∧ ‖j (b x) x c z i‖ ≤ A*T^i := by
  have hr := zero_le_one.trans hR
  induction i with
  | zero =>
    have hg : ‖c * weight x z‖ ≤ |c| * Real.exp (x*R^2) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (weight_bound hx hz) (abs_nonneg _)
    simp only [g,j,pair,pow_zero,mul_one]
    refine ⟨hg.trans (le_mul_of_one_le_right (by positivity) hR),?_⟩
    rw [norm_mul,mul_comm]
    exact mul_le_mul hg hz.2 (norm_nonneg _) (by positivity)
  | succ n ih =>
    simp only [g,j,pair,pow_succ _ n,← mul_assoc _ (_^n)]
    refine ⟨h.growth_step hx n hz.1 ih.1 ih.2,?_⟩
    rw [add_comm]
    exact h.growth_step hx n hz.2 ih.2 ih.1

theorem term_bound (hx : 0 ≤ x) (hR : 1 ≤ R) (c : ℝ)
    {z w : ℂ} (hz : z ∈ annulus R) (hw : w ∈ annulus R) (i : ℕ) :
    let A := |c| * Real.exp (x*R^2) * R
    let T := (R+1) * Real.exp (2*x)
    ‖term (b x) x c z w i‖ ≤ (2*x*T^2)^i / i.factorial * (2*A^2) := by
  let A := |c| * Real.exp (x*R^2) * R
  let T := (R+1) * Real.exp (2*x)
  have hd : |b x (i+1)| ≤ |b x i| := by
    rcases hx.eq_or_lt with rfl|hpos
    · rw [h.initial,abs_zero]
      exact abs_nonneg _
    rw [abs_of_pos (h.positive hpos _),abs_of_pos (h.positive hpos _)]
    exact (h.decreasing hpos (Nat.lt_succ_self _)).le
  have he : ∀ {a : ℝ} {p q : ℂ}, |a| ≤ |b x i| → ‖p‖ ≤ A*T^i → ‖q‖ ≤ A*T^i →
      ‖(a:ℂ)*p*q‖ ≤ (2*x*T^2)^i / i.factorial * A^2 := by
    intro a p q ha hp hq
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hn := ha.trans (h.factorial hx i)
    refine (mul_le_mul (mul_le_mul hn hp (norm_nonneg _) (by positivity)) hq
      (norm_nonneg _) (mul_nonneg ((abs_nonneg a).trans hn) ((norm_nonneg _).trans hp))).trans_eq ?_
    rw [mul_pow (2*x) (T^2), ← pow_mul, Nat.mul_comm 2 i,pow_mul]
    ring
  obtain ⟨hg,hj⟩ := h.growth hx hR c hz i
  obtain ⟨hg',hj'⟩ := h.growth hx hR c hw i
  refine (norm_add_le _ _).trans ((add_le_add (he le_rfl hg hg') (he hd hj hj')).trans_eq ?_)
  dsimp only [A,T]
  ring

theorem series_normal (hx : 0 ≤ x) (hR : 1 ≤ R) (c : ℝ) :
    TendstoUniformlyOn
      (fun n (z : ℂ × ℂ) => ∑ i ∈ Finset.range n, term (b x) x c z.1 z.2 i)
      (fun z => kernel (b x) x c z.1 z.2) atTop ((annulus R) ×ˢ (annulus R)) := by
  let A := |c| * Real.exp (x*R^2) * R
  let T := (R+1) * Real.exp (2*x)
  exact tendstoUniformlyOn_tsum_nat (s := (annulus R) ×ˢ (annulus R))
    (f := fun i (z : ℂ × ℂ) => term (b x) x c z.1 z.2 i)
    ((Real.summable_pow_div_factorial (2*x*T^2)).mul_right (2*A^2))
    (fun i _ hz => h.term_bound hx hR c hz.1 hz.2 i)

end ScalarFlow

end Kpz.Profile.Schur
