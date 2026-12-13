module

public import Squeezing.AuxiliaryBlockWindow

@[expose] public section

/-!
# A mean-field spin block in an inverse-volume field

A selecting field of strength $w/N$ does not disturb concentration
of the total-spin radius. The average component in that field's
direction tends to the Langevin response of the limiting multiplet.
Here $w$ and the exchange coefficient both include inverse temperature.
-/

noncomputable section
namespace Squeezing.AuxiliaryBlock

open Layer.Thermal Filter
open scoped Topology

variable {n : ℕ} {u w r B : ℝ} {U W : ℕ → ℝ}

def selector (n : ℕ) (w q : ℝ) := Real.exp (w*step n*q)

def avg (n : ℕ) (u w : ℝ) (f : Index n → ℝ) :=
  (∑ i, exchangeWeight u i * selector n w (q i) * f i) / mass n u (selector n w)

def polarization (n : ℕ) (u w : ℝ) := avg n u w (fun i => axial i/volume n)

theorem selector_pos (n : ℕ) (w x : ℝ) : 0 < selector n w x := Real.exp_pos _

theorem selector_eq (n : ℕ) (w k : ℝ) :
    selector n w (step n*k) = Real.exp (w/volume n*k) := by
  rw [selector,←mul_assoc, mul_assoc w (step n),←sq,step_sq,mul_one_div]

theorem selector_comparable (hn : 0 < n) (u : ℝ) (hw : |w| ≤ B) :
    Comparable n u 1 (Real.exp B) (weight n u (selector n w)) := by
  apply comparable_weight n u (selector_pos n w) (by simp [selector]) (Real.exp_pos _)
  intro k hk
  have hh := volume_pos hn
  rw [selector_eq,Real.exp_le_exp]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_div,abs_of_pos hh,div_mul_eq_mul_div,div_le_iff₀ hh]
  have ht : |(k:ℝ)| ≤ (n:ℝ) := by
    rw [abs_le]
    simp only [charges,Finset.mem_Icc] at hk
    exact_mod_cast hk
  exact mul_le_mul hw (ht.trans (by rw [volume]; linarith [Nat.cast_nonneg (α:=ℝ) n]))
    (abs_nonneg _) ((abs_nonneg _).trans hw)

theorem selector_bound (U : ℕ → ℝ) (hW : Tendsto W atTop (𝓝 w)) :
    ∀ᶠ n in atTop, Comparable n (U n) 1 (Real.exp (|w|+1))
      (weight n (U n) (selector n (W n))) := by
  filter_upwards [volume_large,hW.abs.eventually
    (eventually_lt_nhds (lt_add_one |w|))] with n hn hw
  exact selector_comparable hn _ hw.le

theorem radius_limit (ho : Ordered u r) (hU : Tendsto U atTop (𝓝 u))
    (hW : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => avg n (U n) (W n) (fun i => |casimirDensity i-r^2|)) atTop (𝓝 0) :=
  concentrated ho hU zero_lt_one (Real.exp_pos _) (selector_bound U hW)

theorem shell_mass (n j : ℕ) (w : ℝ) :
    shellMass n j (selector n w) = band j (w/volume n) := by
  simp only [shellMass,band,selector_eq]

theorem polarization_shift (n : ℕ) (u w c : ℝ) :
    polarization n u w - c = shellSum n (weight n u (selector n w))
      (fun j => angular n j w-c) := by
  have hp := mass_pos n u (selector_pos n w)
  rw [polarization,avg,div_sub' hp.ne',shellSum]
  unfold weight
  rw [←mass_eq]
  have he :
      (∑ i : Index n, exchangeWeight u i * selector n w (q i) * (axial i/volume n)) =
      ∑ j ∈ Finset.range (n+1), bare n u j * (first j (w/volume n)/volume n) := by
    apply (decompose n (fun C k => Real.exp (u*C/volume n) * selector n w (step n*k) *
      (k/volume n))).trans
    apply Finset.sum_congr rfl
    intro j _
    rw [bare,first,Finset.sum_div,mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [selector_eq]
    ring
  rw [he,mass_eq,Finset.sum_mul,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [angular,shell_mass]
  have := band_pos j (w/volume n)
  field_simp

theorem polarization_limit (ho : Ordered u r) (hU : Tendsto U atTop (𝓝 u))
    (hw : 0 < w) (hW : Tendsto W atTop (𝓝 w)) :
    Tendsto (fun n => polarization n (U n) (W n)) atTop (𝓝 (response w r)) := by
  have hb : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (n+1),
      |angular n j (W n)-response w r| ≤ 1 := by
    filter_upwards [volume_large] with n hn j hj
    apply (abs_sub _ _).trans
    rw [abs_of_pos (response_pos hw ho.radius)]
    linarith [angular_bound hn hj (W n),response_lt hw ho.radius,ho.bound]
  have h := local_limit ho hU zero_lt_one (Real.exp_pos _) zero_le_one
    (selector_bound U hW) hb (angular_uniform hw ho.radius hW)
  have ht := h.add_const (response w r)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with n
  rw [←polarization_shift,sub_add_cancel]

end Squeezing.AuxiliaryBlock
