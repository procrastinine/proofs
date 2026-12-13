import Gacs.CA

/-!
# A maximum evaluated at several resolutions

At each node take the logarithm of a sum of exponentials with a chosen
slope. We use finite differences. The same linear functional gives a lower
supporting plane, and an upper bound on changes measured at any larger
slope, provided the latter bound holds at the children.
-/

open Real

noncomputable section

namespace Gacs.Smooth

variable {ι κ : Type*}

/-- The data needed at a node. The supporting-plane inequality is part
of the definition, so no differentiability theorem is needed. -/
structure Form (ι : Type*) where
  val : (ι → ℝ) → ℝ
  slope : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ
  tangent : ∀ z y, slope z (y-z) ≤ val y - val z

namespace Form

def leaf (i : ι) : Form ι where
  val z := z i
  slope _ := LinearMap.proj i
  tangent := fun _ _ => le_rfl

def trivial (ι : Type*) : Form ι where
  val _ := 0
  slope _ := 0
  tangent := by simp

variable (f : Form ι)

/-- A leaf charge `D` pays for the exponential of an increase `d` at scale `s`. -/
def Pays (s : ℝ) (d D : ι → ℝ) : Prop :=
  ∀ z, exp (s * (f.val (z+d) - f.val z)) ≤ 1 + s * f.slope z D

/-- Only values on `F` affect the average, with nonnegative weights summing to one. -/
def Local (F : Finset ι) : Prop :=
  ∀ z d a, (∀ i ∈ F, a ≤ d i) → a ≤ f.slope z d

theorem Local.upper {f : Form ι} {F : Finset ι} (h : f.Local F)
    (z d : ι → ℝ) (a : ℝ) (hd : ∀ i ∈ F, d i ≤ a) : f.slope z d ≤ a := by
  have hh := h z (-d) (-a) fun i hi => neg_le_neg (hd i hi)
  simpa using hh

theorem Local.mono {f : Form ι} {F : Finset ι} (h : f.Local F)
    (z d b : ι → ℝ) (hd : ∀ i ∈ F, d i ≤ b i) : f.slope z d ≤ f.slope z b := by
  have hh := h z (b-d) 0 fun i hi => sub_nonneg.mpr (hd i hi)
  simpa [sub_nonneg] using hh

theorem Local.inc {f : Form ι} {F : Finset ι} (h : f.Local F)
    (z y : ι → ℝ) (a : ℝ) (hd : ∀ i ∈ F, y i - z i ≤ a) : f.val y - f.val z ≤ a := by
  have hh := h.upper y (y-z) a hd
  have ht := f.tangent y z
  rw [map_sub] at ht hh
  linarith

theorem Local.pays {f : Form ι} {F : Finset ι} (h : f.Local F)
    {s R q : ℝ} (hs : 0 < s) (hR : 0 ≤ R) {d D : ι → ℝ}
    (hd : ∀ i ∈ F, d i ≤ R ∧ d i ≤ q)
    (hD : ∀ i ∈ F, exp (s*q) * R ≤ D i) : f.Pays s d D := by
  intro z
  let v := f.val (z+d) - f.val z
  have hv : v ≤ q := h.inc z (z+d) q (fun i hi => by simpa using (hd i hi).2)
  have hv' : v ≤ R := h.inc z (z+d) R (fun i hi => by simpa using (hd i hi).1)
  have h₁ := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (s*v)) (exp_pos (s*v)).le
  rw [exp_neg, mul_inv_cancel₀ (exp_pos _).ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hv' (exp_pos (s*v)).le
  have h₃ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hv hs.le)) hR
  have h₄ := mul_le_mul_of_nonneg_left ((h₂.trans h₃).trans (h z D _ hD)) hs.le
  change exp (s*v) ≤ _
  linarith

section Combine

variable (I : Finset κ) (g : κ → Form ι) (t : ℝ)

def mass (z : ι → ℝ) := ∑ i ∈ I, exp (t*(g i).val z)

def weight (z : ι → ℝ) (i : κ) := exp (t * (g i).val z) / mass I g t z

def value (z : ι → ℝ) := log (mass I g t z) / t

theorem mass_pos (hI : I.Nonempty) (z : ι → ℝ) : 0 < mass I g t z :=
  Finset.sum_pos (fun _ _ => exp_pos _) hI

theorem weight_pos (hI : I.Nonempty) (z : ι → ℝ) (i : κ) : 0 ≤ weight I g t z i :=
  div_nonneg (exp_pos _).le (mass_pos _ _ _ hI _).le

theorem weight_sum (hI : I.Nonempty) (z : ι → ℝ) :
    ∑ i ∈ I, weight I g t z i = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (mass_pos _ _ _ hI _).ne'

theorem change_value (hI : I.Nonempty) (ht : 0 < t) (z y : ι → ℝ) :
    exp (t * (value I g t y - value I g t z)) =
      ∑ i ∈ I, weight I g t z i * exp (t * ((g i).val y - (g i).val z)) := by
  rw [mul_sub, value, value, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne',
    exp_sub, exp_log (mass_pos _ _ _ hI _), exp_log (mass_pos _ _ _ hI _)]
  unfold weight
  conv_lhs => rw [mass, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_sub, exp_sub]
  have hm := mass_pos I g t hI z
  field_simp

theorem combined_tangent (hI : I.Nonempty) (ht : 0 < t) (z y : ι → ℝ) :
    (∑ i ∈ I, weight I g t z i * (g i).slope z (y-z)) ≤
      value I g t y - value I g t z := by
  rw [← mul_le_mul_iff_right₀ ht, ← exp_le_exp, change_value I g t hI ht]
  have h := convexOn_exp.map_sum_le (p := fun i => t * (g i).slope z (y-z))
    (fun i _ => weight_pos I g t hI z i) (weight_sum I g t hI z)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  rw [Finset.mul_sum]
  have he (i : κ) : t * (weight I g t z i * (g i).slope z (y-z)) =
      weight I g t z i * (t * (g i).slope z (y-z)) := mul_left_comm ..
  simp_rw [he]
  refine h.trans (Finset.sum_le_sum ?_)
  exact fun i _ => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((g i).tangent _ _) ht.le))
    (weight_pos _ _ _ hI _ _)

def combine (hI : I.Nonempty) (ht : 0 < t) : Form ι where
  val := value I g t
  slope z := ∑ i ∈ I, weight I g t z i • (g i).slope z
  tangent z y := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
      combined_tangent I g t hI ht z y

variable (hI : I.Nonempty) (ht : 0 < t)

theorem slope_eq (z d : ι → ℝ) :
    (combine I g t hI ht).slope z d =
      ∑ i ∈ I, weight I g t z i * (g i).slope z d := by
  simp only [combine, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem combine_local {F : Finset ι} (h : ∀ i ∈ I, (g i).Local F) :
    (combine I g t hI ht).Local F := by
  intro z d a hd
  rw [slope_eq]
  calc
    a = ∑ i ∈ I, weight I g t z i * a := by rw [← Finset.sum_mul, weight_sum I g t hI, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h i hi z d a hd) (weight_pos _ _ _ hI _ _)

theorem combine_ge {i : κ} (hi : i ∈ I) (z : ι → ℝ) :
    (g i).val z ≤ (combine I g t hI ht).val z := by
  change _ ≤ value I g t z
  rw [value, le_div_iff₀ ht, mul_comm, ← exp_le_exp, exp_log (mass_pos _ _ _ hI _)]
  exact Finset.single_le_sum (fun i _ => (exp_pos _).le) hi

theorem combine_le (z : ι → ℝ) {a : ℝ} (h : ∀ i ∈ I, (g i).val z ≤ a) :
    (combine I g t hI ht).val z ≤ a + log (I.card:ℝ)/t := by
  have hc : 0 < (I.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hI
  change value I g t z ≤ _
  rw [value, div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne', ← exp_le_exp,
    exp_log (mass_pos _ _ _ hI _), exp_add, exp_log hc, mul_comm a t, mul_comm]
  simpa only [mass, nsmul_eq_mul] using Finset.sum_le_card_nsmul I
    (fun i => exp (t*(g i).val z)) (exp (t*a))
    (fun i hi => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h i hi) ht.le))


theorem combine_pays {s : ℝ} (hs : t ≤ s) {d D : ι → ℝ}
    (h : ∀ i ∈ I, (g i).Pays s d D) :
    (combine I g t hI ht).Pays s d D := by
  intro z
  have he (x : ℝ) : exp (s*x) = (exp (t*x)) ^ (s/t) := by
    rw [← Real.exp_mul, show t*x*(s/t) = s*x by field_simp]
  let w := weight I g t z
  let a := fun i => exp (t*((g i).val (z+d) - (g i).val z))
  have hu := (convexOn_rpow ((one_le_div ht).mpr hs)).map_sum_le (p := a)
    (fun i _ => weight_pos I g t hI z i) (weight_sum I g t hI z)
    (fun i _ => (exp_pos _).le)
  simp only [smul_eq_mul] at hu
  rw [he]
  change exp (t*(value I g t (z+d)-value I g t z)) ^ (s/t) ≤ _
  rw [change_value I g t hI ht]
  refine hu.trans ?_
  calc
    _ ≤ ∑ i ∈ I, w i * (1 + s * (g i).slope z D) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (by unfold a; rw [← he]; exact h i hi z)
        (weight_pos I g t hI z i)
    _ = _ := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, w, weight_sum I g t hI,
        slope_eq, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end Combine
end Form
end Gacs.Smooth
