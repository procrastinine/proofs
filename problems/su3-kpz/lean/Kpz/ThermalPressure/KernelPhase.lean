import Kpz.ThermalPressure.KernelMetric
import Kpz.ThermalPressure.KernelRectangle

/-!
# The size of the exchange at conjugate rapidities

At rapidities `u ± iy` the exchange of two equal registers has real
eigenvalues. Each is a product of ratios `(k-4y)/(k+4y)`, up to a sign.
For a rectangle of width `s` the integers `k` along one coordinate stay
above `2`, `4`, …, `2s`, so the product telescopes. Its inverse is at most
a power of `s/(1-2y)`.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure.Kernel

section
variable {J I : Type*}

/-- Coordinates of width `s`: along each axis there are at most `s` steps,
and the gap of the `n`th one is at least `2(s-n)`. -/
def Wide (C : Coordinates J I) (s : ℕ) : Prop :=
  ∀ j i, C.pos j i ≤ s ∧ ∀ n < C.pos j i, ∃ k : ℤ, 2*((s:ℤ)-n) ≤ k ∧ C.diff i n = -(k:ℝ)

/-- One ratio of the exchange eigenvalues. -/
def ratioAt (k x : ℝ) := (k-2*x)/(k+2*x)

lemma ratio_inv_le {r k : ℝ} {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hr : 1 ≤ r) (hk : 2*r ≤ k) :
    1 ≤ (ratioAt k x)⁻¹ ∧ (ratioAt k x)⁻¹ ≤ (r+x)/(r-x) := by
  have h₁ : 0 < k-2*x := by linarith
  have h₂ : 0 < r-x := by linarith
  rw [ratioAt,inv_div,one_le_div h₁,div_le_div_iff₀ h₁ h₂]
  exact ⟨by linarith,by nlinarith⟩

/-- The telescoping bound for the product along one axis. -/
lemma axis_product {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (s : ℕ) (f : ℕ → ℝ) (p : ℕ) (hp : p ≤ s)
    (hf : ∀ n < p, 1 ≤ f n ∧ f n ≤ (((s:ℝ)-n)+x)/(((s:ℝ)-n)-x)) :
    1 ≤ ∏ n ∈ range p, f n ∧ ∏ n ∈ range p, f n ≤ (s:ℝ)*(s+1)/(1-x) + 1 := by
  have h₀ : 0 < 1-x := by linarith
  let g : ℕ → ℝ := fun r => if r = 0 then 1 else (r:ℝ)*(r+1)/(1-x)
  have hg (r : ℕ) : 1 ≤ g r := by
    by_cases hr : r = 0
    · simp [g,hr]
    have h₁ : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    simp only [g,hr,ite_false]
    rw [one_le_div h₀]
    nlinarith
  have hstep (r : ℕ) : (((r:ℝ)+1)+x)/(((r:ℝ)+1)-x) * g r ≤ g (r+1) := by
    have hd : 0 < ((r:ℝ)+1)-x := by have := Nat.cast_nonneg (α:=ℝ) r; linarith
    by_cases hr : r = 0
    · subst hr
      simp only [g,ite_true,Nat.cast_zero,zero_add,mul_one,one_ne_zero,ite_false,Nat.cast_one,one_mul]
      exact div_le_div_of_nonneg_right (by linarith) h₀.le
    have h₁ : (1:ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    simp only [g,hr,ite_false,Nat.succ_ne_zero,Nat.cast_add,Nat.cast_one]
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos hd h₀) h₀]
    have he : (((r:ℝ)+1)+x) * ((r:ℝ)*(r+1)) ≤ (((r:ℝ)+1)*(r+1+1)) * (((r:ℝ)+1)-x) := by
      nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)+1 by linarith) (show 0 ≤ (r:ℝ) by linarith),
        mul_nonneg (show 0 ≤ (r:ℝ)+1 by linarith) hx]
    calc
      _ = ((((r:ℝ)+1)+x) * ((r:ℝ)*(r+1))) * (1-x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he h₀.le
      _ = _ := by ring
  have hm : 1 ≤ ∏ n ∈ range p, f n ∧ (∏ n ∈ range p, f n) * g (s-p) ≤ g s := by
    induction p with
    | zero => simp
    | succ p ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega) (fun n hn => hf n (by omega))
      obtain ⟨h₃,h₄⟩ := hf p (by omega)
      rw [prod_range_succ]
      refine ⟨one_le_mul_of_one_le_of_one_le h₁ h₃,?_⟩
      have he : ((s:ℝ)-p) = ((s-(p+1):ℕ):ℝ)+1 := by
        rw [Nat.cast_sub hp]; push_cast; ring
      have hh := hstep (s-(p+1))
      rw [← he,show s-(p+1)+1 = s-p by omega] at hh
      calc
        _ = (∏ n ∈ range p, f n) * (f p * g (s-(p+1))) := by ring
        _ ≤ (∏ n ∈ range p, f n) * g (s-p) := by
          refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h₁)
          exact (mul_le_mul_of_nonneg_right h₄ (zero_le_one.trans (hg _))).trans hh
        _ ≤ _ := h₂
  refine ⟨hm.1,?_⟩
  have h₁ : ∏ n ∈ range p, f n ≤ g s :=
    (le_mul_of_one_le_right (zero_le_one.trans hm.1) (hg _)).trans hm.2
  refine h₁.trans ?_
  by_cases hs : s = 0
  · simp [g,hs]
  · simp only [g,hs,ite_false]; linarith

variable [Fintype I]

/-- The modulus of an exchange eigenvalue at difference `2iy`. -/
def weightAt (C : Coordinates J I) (y : ℝ) (j : J) : ℝ :=
  ∏ i, ∏ n ∈ range (C.pos j i), ratioAt (-C.diff i n) (2*y)

def signAt (C : Coordinates J I) (j : J) : ℝ := ∏ i : I, ∏ _n ∈ range (C.pos j i), (-1)

/-- The bound for a product over all axes. -/
def spread (s c : ℕ) (y : ℝ) : ℝ := ((s:ℝ)*(s+1)/(1-2*y) + 1)^c

variable {C : Coordinates J I} {s : ℕ} {y : ℝ}

lemma sign_square (C : Coordinates J I) (j : J) : signAt C j * signAt C j = 1 := by
  rw [signAt,← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_eq_one fun _ _ => by norm_num

lemma weight_bounds (h : Wide C s) (hy : 0 ≤ y) (hy' : y < 1/2) (j : J) :
    0 < weightAt C y j ∧ weightAt C y j ≤ 1 ∧
      (weightAt C y j)⁻¹ ≤ spread s (Fintype.card I) y := by
  have ha (i : I) := axis_product (x:=2*y) (by linarith) (by linarith) s
    (fun n => (ratioAt (-C.diff i n) (2*y))⁻¹) (C.pos j i) (h j i).1 (fun n hn => by
      obtain ⟨k,hk,he⟩ := (h j i).2 n hn
      have hn' : (n:ℝ)+1 ≤ s := by exact_mod_cast (show n+1 ≤ s by have := (h j i).1; omega)
      have hk' : 2*((s:ℝ)-n) ≤ k := by exact_mod_cast hk
      rw [he,neg_neg]
      exact ratio_inv_le (by linarith) (by linarith) (by linarith) hk')
  have hi : (weightAt C y j)⁻¹ = ∏ i, ∏ n ∈ range (C.pos j i), (ratioAt (-C.diff i n) (2*y))⁻¹ := by
    rw [weightAt,← prod_inv_distrib]
    exact prod_congr rfl fun i _ => (prod_inv_distrib _).symm
  have h₁ : 1 ≤ (weightAt C y j)⁻¹ := by
    rw [hi]
    calc
      (1:ℝ) = ∏ _i : I, 1 := prod_const_one.symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => (ha i).1
  have h₂ : 0 < weightAt C y j := inv_pos.mp (zero_lt_one.trans_le h₁)
  refine ⟨h₂,(one_le_inv₀ h₂).mp h₁,?_⟩
  rw [hi,spread,← Finset.card_univ,← prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (ha i).1) fun i _ => (ha i).2

lemma phase_value {k : ℝ} (hk : 0 < k) (hy : 0 ≤ y) (hd : 0 < k-4*y) :
    rationalPhase (-k) (2*(y*Complex.I)) = ((-1:ℝ):ℂ) * (ratioAt k (2*y) : ℝ) ∧
    rationalPhase (-k) (-(2*(y*Complex.I))) = ((-1:ℝ):ℂ) * ((ratioAt k (2*y))⁻¹ : ℝ) ∧
    rationalPhase (-k) 0 = ((-1:ℝ):ℂ) := by
  have ht : tip ≠ 0 := by simp [tip]
  have h₁ : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h₂ : (k:ℂ)+4*y ≠ 0 := by exact_mod_cast (show k+4*y ≠ 0 by linarith)
  have h₃ : (k:ℂ)-4*y ≠ 0 := by exact_mod_cast hd.ne'
  have e : (2*((y:ℂ)*Complex.I)) = tip*(4*y) := by unfold tip; ring
  have r : ((ratioAt k (2*y) : ℝ):ℂ) = ((k:ℂ)-4*y)/((k:ℂ)+4*y) := by
    rw [ratioAt]; push_cast; ring
  rw [Complex.ofReal_inv,r,e,inv_div]
  unfold rationalPhase
  push_cast
  refine ⟨?_,?_,?_⟩
  · rw [show tip*(4*(y:ℂ)) + tip * -(k:ℂ) = tip * (-((k:ℂ)-4*y)) by ring,
      show tip*(4*(y:ℂ)) - tip * -(k:ℂ) = tip * ((k:ℂ)+4*y) by ring,mul_div_mul_left _ _ ht]
    ring
  · rw [show -(tip*(4*(y:ℂ))) + tip * -(k:ℂ) = tip * (-((k:ℂ)+4*y)) by ring,
      show -(tip*(4*(y:ℂ))) - tip * -(k:ℂ) = tip * ((k:ℂ)-4*y) by ring,mul_div_mul_left _ _ ht]
    ring
  · rw [show 0 + tip * -(k:ℂ) = tip*k * (-1) by ring,show 0 - tip * -(k:ℂ) = tip*k*1 by ring,
      mul_div_mul_left _ _ (mul_ne_zero ht h₁)]
    norm_num

/-- The exchange eigenvalues at `2iy`, `-2iy` and zero. -/
lemma raw_values (h : Wide C s) (hy : 0 ≤ y) (hy' : y < 1/2) (j : J) :
    rawComplex C (2*(y*Complex.I)) j = (signAt C j : ℂ) * (weightAt C y j : ℝ) ∧
    rawComplex C (-(2*(y*Complex.I))) j = (signAt C j : ℂ) * ((weightAt C y j)⁻¹ : ℝ) ∧
    rawComplex C 0 j = (signAt C j : ℂ) := by
  have hp (i : I) (n : ℕ) (hn : n ∈ range (C.pos j i)) :=
    phase_value (y:=y) (k:=-C.diff i n) (by
      obtain ⟨k,hk,he⟩ := (h j i).2 n (mem_range.mp hn)
      have : (0:ℝ) < k := by exact_mod_cast (show 0 < k by
        have := (h j i).1; have := mem_range.mp hn; omega)
      rw [he]; linarith) hy (by
      obtain ⟨k,hk,he⟩ := (h j i).2 n (mem_range.mp hn)
      have : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by
        have := (h j i).1; have := mem_range.mp hn; omega)
      rw [he]; linarith)
  simp only [neg_neg] at hp
  refine ⟨?_,?_,?_⟩
  · simp only [rawComplex,signAt,weightAt,Complex.ofReal_prod,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => prod_congr rfl fun n hn => (hp i n hn).1
  · simp only [rawComplex,signAt,weightAt,← prod_inv_distrib,Complex.ofReal_prod,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => prod_congr rfl fun n hn => (hp i n hn).2.1
  · simp only [rawComplex,signAt,Complex.ofReal_prod]
    exact prod_congr rfl fun i _ => prod_congr rfl fun n hn => (hp i n hn).2.2

end

section
variable {N : ℕ} {G : LieAlg N} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {A : Rep G ι} {B : Rep G κ} {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {S : PairSpectrum A B J} {s : ℕ} {C : Cominuscule S s s I L}

/-- The coordinates given by two highest weights of equal width are wide. -/
lemma wide_chart (h : C.IntegralHeights) : Wide C.chart s := by
  intro j i
  have hm := C.bounded j i
  refine ⟨by change C.m j i ≤ s; omega,fun n hn => ?_⟩
  obtain ⟨u,hu,he⟩ := h i
  change n < C.m j i at hn
  refine ⟨(s : ℤ) + s + u - 2*n - 1,by omega,?_⟩
  change C.axis i (n+1) - C.axis i n = _
  rw [C.axis_diff,he]
  push_cast
  rfl

end

end Kpz.ThermalPressure.Kernel
