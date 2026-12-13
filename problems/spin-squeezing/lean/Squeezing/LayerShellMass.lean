module

public import Squeezing.LayerVariation

@[expose] public section

/-!
# Truncating the charge sum in each spin sector

When the total spin is macroscopic, the missing charges in the sum
over one spin multiplet have exponentially small weight. The probability
of the other sectors is itself exponentially small. This controls the
exchange *energy*, including its factor of the volume.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter
open scoped Topology

variable {n j : ℕ} {u m c : ℝ} {f : ℝ → ℝ}

def shellMass (n j : ℕ) (f : ℝ → ℝ) :=
  ∑ k ∈ charges j, f (step n * k)

def casimirDensity (i : Index n) := radial i / volume n^2

def integral (n : ℕ) (u : ℝ) (f h : ℝ → ℝ) :=
  ∑ i : Index n, exchangeWeight u i * f (q i) * h (casimirDensity i)

def radialMean (n : ℕ) (u : ℝ) (f : ℝ → ℝ) :=
  integral n u f id / mass n u f

def deficit (n : ℕ) (u m c : ℝ) :=
  (volume n + 1) * (rare n u m (m/2) + Real.exp (-(c*(m/2)^2)*volume n))

theorem integral_eq (n : ℕ) (u : ℝ) (f h : ℝ → ℝ) :
    integral n u f h =
      ∑ j ∈ Finset.range (n+1), bare n u j * shellMass n j f * h (density n j) := by
  apply (decompose n (fun r k => Real.exp (u*r/volume n)*f (step n*k)*h (r/volume n^2))).trans
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_mul,←Finset.mul_sum,bare,shellMass,density]
  ring

theorem mass_eq (n : ℕ) (u : ℝ) (f : ℝ → ℝ) :
    mass n u f = ∑ j ∈ Finset.range (n+1), bare n u j * shellMass n j f := by
  simpa only [integral,mass,mul_one] using integral_eq n u f (fun _ => 1)

theorem shellMass_lower (n j : ℕ) (hf : ∀ x, 0 < f x) :
    f 0 ≤ shellMass n j f := by
  have ht := Finset.single_le_sum (f:=fun k : ℤ => f (step n*k))
    (fun _ _ => (hf _).le) (zero_charge j)
  simpa only [Int.cast_zero,mul_zero] using! ht

theorem mass_lower (n : ℕ) (u : ℝ) (hf : ∀ x, 0 < f x) :
    f 0 * total n u ≤ mass n u f := by
  rw [mass_eq,mul_comm,total,Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (shellMass_lower _ _ hf) (bare_nonneg _ _ _)

theorem shellMass_bound (hn : 0 < n) (hj : j ∈ Finset.range (n+1)) (hm : 0 < m)
    (hc : 0 < c) (hf : ∀ x, 0 < f x) (hg : ∀ x, f x ≤ gaussian c x) :
    |shellMass n j f - shellMass n n f| ≤ (volume n+1) *
    ((if m/2 ≤ |radius n j - m| then 1 else 0) +
      Real.exp (-(c*(m/2)^2)*volume n)) := by
  let A := charges n \ charges j
  let D := (if m/2 ≤ |radius n j-m| then (1:ℝ) else 0) +
    Real.exp (-(c*(m/2)^2)*volume n)
  have hD : 0 ≤ D := by unfold D; split_ifs <;> positivity
  have h := volume_pos hn
  have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsub : charges j ⊆ charges n := by
    intro k hk
    rw [charges,Finset.mem_Icc] at hk ⊢
    omega
  have ht (k : ℤ) (hk : k ∈ A) : f (step n*k) ≤ D := by
    have hk' := (Finset.mem_sdiff.mp hk).2
    apply (hg _).trans
    unfold D
    split_ifs with hh
    · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    rw [zero_add,gaussian,Real.exp_le_exp,mul_pow,step_sq]
    have hj' : m/2*volume n ≤ j := by
      have hu : m/2 ≤ radius n j := by linarith [neg_le_abs (radius n j-m)]
      exact (le_div_iff₀ h).mp hu
    have he : (j:ℝ) ≤ |(k:ℝ)| := by
      rw [charges,Finset.mem_Icc] at hk'
      have := le_abs_self k
      have := neg_le_abs k
      exact_mod_cast (show (j:ℤ) ≤ |k| by omega)
    have hs := pow_le_pow_left₀ (by positivity) (hj'.trans he) 2
    rw [sq_abs] at hs
    field_simp
    linarith
  have he := Finset.sum_sdiff hsub (f:=fun k : ℤ => f (step n*k))
  have hh : (A.card:ℝ) ≤ volume n+1 := by
    have hu : A.card ≤ 2*n+1 :=
      (Finset.card_le_card Finset.sdiff_subset).trans_eq (charge_count n)
    unfold volume
    exact_mod_cast hu
  rw [abs_sub_comm,shellMass,shellMass,←eq_sub_of_add_eq he,
    abs_of_nonneg (Finset.sum_nonneg (fun _ _ => (hf _).le))]
  apply (Finset.sum_le_sum ht).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hh hD

theorem integral_error (hn : 0 < n) (u : ℝ) (hm : 0 < m) (hc : 0 < c)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, f x ≤ gaussian c x)
    {g : ℝ → ℝ} (hh : ∀ x ∈ Set.Icc (0:ℝ) 1, |g x| ≤ 1) :
    |integral n u f g - shellMass n n f *
      (∑ j ∈ Finset.range (n+1), bare n u j*g (density n j))| ≤
      deficit n u m c * total n u := by
  let e := Real.exp (-(c*(m/2)^2)*volume n)
  let A j := if m/2 ≤ |radius n j - m| then (1:ℝ) else 0
  have ht (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      |bare n u j * shellMass n j f * g (density n j) -
        shellMass n n f * (bare n u j*g (density n j))| ≤
        bare n u j * ((volume n+1)*(A j+e)) := by
    rw [show bare n u j * shellMass n j f * g (density n j) -
        shellMass n n f * (bare n u j*g (density n j)) =
        bare n u j * (shellMass n j f - shellMass n n f) * g (density n j) by ring,
      abs_mul,abs_mul,abs_of_nonneg (bare_nonneg _ _ _)]
    apply (mul_le_of_le_one_right (by exact mul_nonneg (bare_nonneg _ _ _) (abs_nonneg _))
      (hh _ (density_bound hn hj))).trans
    exact mul_le_mul_of_nonneg_left (shellMass_bound hn hj hm hc hf hg) (bare_nonneg _ _ _)
  rw [integral_eq,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum ht).trans_eq
  have hz := total_pos hn u
  have ha (j : ℕ) : bare n u j*((volume n+1)*(A j+e)) =
      (volume n+1)*((if m/2 ≤ |radius n j - m| then bare n u j else 0) + bare n u j*e) := by
    unfold A
    split_ifs <;> ring
  simp_rw [ha]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_mul,deficit,rare]
  change _ * (_ + total n u * e) = _
  unfold e
  field_simp

theorem radialMean_error (hn : 0 < n) (u : ℝ) (hm : 0 < m) (hc : 0 < c)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, f x ≤ gaussian c x) :
    |radialMean n u f - radiusMean n u| ≤ deficit n u m c / f 0 := by
  have hh : ∀ x ∈ Set.Icc (0:ℝ) 1, |x-radiusMean n u| ≤ 1 := by
    intro x hx
    rw [abs_le]
    obtain ⟨ha,hb⟩ := radiusMean_bounds hn u
    constructor <;> linarith [hx.1,hx.2]
  have ht := integral_error hn u hm hc hf hg (g:=fun x => x-radiusMean n u) hh
  have hz := total_pos hn u
  have he : (∑ j ∈ Finset.range (n+1), bare n u j * (density n j - radiusMean n u)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,radiusMean]
    change _ - total n u * (_/total n u) = 0
    rw [mul_div_cancel₀ _ hz.ne',sub_self]
  rw [he,mul_zero,sub_zero] at ht
  have ht' : |integral n u f id - mass n u f * radiusMean n u| ≤
      deficit n u m c * total n u := by
    simpa only [integral,id_eq,mass,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul] using ht
  have hD := mass_pos n u hf
  have hP := hf 0
  have h₀ : 0 ≤ deficit n u m c := by
    have := volume_pos hn
    have := rare_nonneg hn u m (m/2)
    unfold deficit
    positivity
  rw [radialMean,div_sub' hD.ne',abs_div,abs_of_pos hD,div_le_div_iff₀ hD hP]
  linear_combination f 0*ht' + deficit n u m c*mass_lower n u hf

theorem deficit_limit (ho : Ordered u m) {U : ℕ → ℝ} (hU : Tendsto U atTop (𝓝 u))
    (hc : 0 < c) :
    Tendsto (fun n => volume n*deficit n (U n) m c) atTop (𝓝 0) := by
  have hm := ho.radius
  have h := (tail ho hU (half_pos hm) 2).add
    (polynomial_decay 2 (show 0 < c*(m/2)^2 by positivity) 0)
  simp only [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [volume_large] with n hn
    have := volume_pos hn
    have := rare_nonneg hn (U n) m (m/2)
    unfold deficit
    positivity
  · filter_upwards [volume_large] with n hn
    have := volume_pos hn
    have hr := rare_nonneg hn (U n) m (m/2)
    unfold deficit
    linear_combination (volume n+1)*hr +
      (volume n+1)*(Real.exp_pos (-(c*(m/2)^2)*volume n)).le

end Squeezing.Layer.Thermal
