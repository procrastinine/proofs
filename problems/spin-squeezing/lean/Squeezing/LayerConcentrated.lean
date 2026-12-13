module

public import Squeezing.LayerShellMass

@[expose] public section

/-!
# Concentration under subextensive changes of the Boltzmann weights

A bounded factor per charge and a positive lower bound on the
partition function relative to the zero-charge sector suffice. The
claim also applies to observables that depend on the volume, provided
their values near the ordered radius converge uniformly.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter
open scoped Topology

variable {n : ℕ} {u m d D B ε δ : ℝ} {U : ℕ → ℝ}

def shellSum (n : ℕ) (w h : ℕ → ℝ) :=
  (∑ j ∈ Finset.range (n+1), w j * h j) / ∑ j ∈ Finset.range (n+1), w j

structure Comparable (n : ℕ) (u d D : ℝ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ j ∈ Finset.range (n+1), 0 ≤ w j
  above : ∀ j ∈ Finset.range (n+1), w j ≤ D*(volume n+1)*bare n u j
  below : d * total n u ≤ ∑ j ∈ Finset.range (n+1), w j

theorem window (hn : 0 < n) (hd : 0 < d) (hD : 0 < D) (hB : 0 ≤ B)
    {w h : ℕ → ℝ} (hw : Comparable n u d D w)
    (hb : ∀ j ∈ Finset.range (n+1), |h j| ≤ B) (he : 0 < ε)
    (ht : ∀ j ∈ Finset.range (n+1), |radius n j-m| < δ → |h j| ≤ ε) :
    |shellSum n w h| ≤ ε + (B*D/d)*((volume n+1)*rare n u m δ) := by
  have hz := mul_pos hd (total_pos hn u)
  have hp := hz.trans_le hw.below
  have hN := volume_pos hn
  have hrare := rare_nonneg hn u m δ
  rw [shellSum,abs_div,abs_of_pos hp,div_le_iff₀ hp,add_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (add_le_add_right
    (mul_le_mul_of_nonneg_left hw.below (show 0 ≤ (B*D/d)*((volume n+1)*rare n u m δ)
      by positivity)) _)
  have eq : (B*D/d)*((volume n+1)*rare n u m δ)*(d*total n u) =
      B*(D*(volume n+1))*
      ∑ j ∈ Finset.range (n+1) with δ ≤ |radius n j-m|, bare n u j := by
    have := total_pos hn u
    unfold rare
    field_simp
  rw [eq,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  have hp' := hw.nonneg j hj
  rw [abs_mul,abs_of_nonneg hp']
  split_ifs with ha
  · exact (mul_le_mul_of_nonneg_left (hb j hj) hp').trans
      ((show w j*B ≤ B*(D*(volume n+1))*bare n u j by
        linear_combination B * hw.above j hj).trans (le_add_of_nonneg_left (by positivity)))
  · rw [mul_zero,add_zero,mul_comm (w j)]
    exact mul_le_mul_of_nonneg_right (ht j hj (lt_of_not_ge ha)) hp'

theorem local_limit (ho : Ordered u m) (hU : Tendsto U atTop (𝓝 u))
    (hd : 0 < d) (hD : 0 < D) (hB : 0 ≤ B)
    {w h : ℕ → ℕ → ℝ} (hw : ∀ᶠ n in atTop, Comparable n (U n) d D (w n))
    (hb : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (n+1), |h n j| ≤ B)
    (ht : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      ∀ j ∈ Finset.range (n+1), |radius n j-m| < δ → |h n j| ≤ ε) :
    Tendsto (fun n => shellSum n (w n) (h n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hδ,hnear⟩ := ht _ (half_pos he)
  have hrare := (tail ho hU hδ 1).const_mul (B*D/d)
  simp only [pow_one,mul_zero] at hrare
  filter_upwards [volume_large,hw,hb,hnear,hrare.eventually
    (eventually_lt_nhds (half_pos he))] with n hn hc hb' ht' hr
  rw [Real.dist_eq,sub_zero]
  linarith only [window hn hd hD hB hc hb' (half_pos he) ht',hr]

def weight (n : ℕ) (u : ℝ) (f : ℝ → ℝ) (j : ℕ) := bare n u j * shellMass n j f

theorem comparable_weight (n : ℕ) (u : ℝ) {f : ℝ → ℝ} (hf : ∀ x, 0 < f x)
    (hl : d ≤ f 0) (hD : 0 < D)
    (hu : ∀ k ∈ charges n, f (step n * k) ≤ D) : Comparable n u d D (weight n u f) := by
  constructor
  · exact fun j _ => mul_nonneg (bare_nonneg _ _ _) ((hf _).le.trans (shellMass_lower _ _ hf))
  · intro j hj
    have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have ht : charges j ⊆ charges n := by
      intro k hk
      simp only [charges,Finset.mem_Icc] at hk ⊢
      omega
    have hc : ((charges j).card:ℝ) ≤ volume n+1 := by
      rw [charge_count,volume]
      exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hj') 1
    rw [weight,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (bare_nonneg n u j)
    calc
      _ ≤ ∑ _ ∈ charges j, D := Finset.sum_le_sum fun k hk => hu k (ht hk)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm D]
        exact mul_le_mul_of_nonneg_right hc hD.le
  · unfold weight
    rw [←mass_eq]
    exact (mul_le_mul_of_nonneg_right hl (Finset.sum_nonneg
      fun j _ => bare_nonneg n u j)).trans (mass_lower n u hf)

theorem concentrated (ho : Ordered u m) (hU : Tendsto U atTop (𝓝 u))
    (hd : 0 < d) (hD : 0 < D) {f : ℕ → ℝ → ℝ}
    (hw : ∀ᶠ n in atTop, Comparable n (U n) d D (weight n (U n) (f n))) :
    Tendsto (fun n => integral n (U n) (f n) (fun x => |x-m^2|) / mass n (U n) (f n))
      atTop (𝓝 0) := by
  simp only [integral_eq,mass_eq]
  apply local_limit ho hU hd hD zero_le_one hw (h:=fun n j => |density n j-m^2|)
  · filter_upwards [volume_large] with n hn j hj
    obtain ⟨hl,hr⟩ := density_bound hn hj
    rw [abs_abs,abs_le]
    constructor <;> nlinarith [ho.radius,ho.bound]
  · intro ε he
    refine ⟨ε/2,half_pos he,?_⟩
    filter_upwards [volume_large,inv_volume.eventually
      (eventually_lt_nhds (half_pos he))] with n hn hv j hj ha
    obtain ⟨hl,hr⟩ := radius_bound hn hj
    have h₁ : |radius n j^2 - m^2| ≤ ε/2 := by
      have hm := ho.radius
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ radius n j + m by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ho.bound])).trans ha.le
    have h := volume_pos hn
    have h₂ := div_le_div_of_nonneg_right (show radius n j ≤ 1 by linarith) h.le
    rw [abs_abs,density_eq hn,abs_le]
    rw [abs_le] at h₁
    constructor <;> linarith [show 0 ≤ radius n j/volume n by positivity]

end Squeezing.Layer.Thermal
