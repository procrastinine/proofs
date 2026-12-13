module

public import Quench.Potts.Torus.LineExpIteration
public import Quench.Three.Spin.Exponential
public import Quench.Three.Short.Row

/-!
# Exponential integrability for spin columns

The integrated two-point function on a row controls the second
moment of its total spin. Transposition then supplies the same
exponential estimate for either orientation.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Filter Topology Real Heat SpinTorus FK
open Quench.Potts.Three.Modular

local notation "A" => meanSpin normalization
local notation "w₀" => SpinTorus.weight (SpinTorus.scale normalization) (bond Spectral.ell)
local notation "ζ₀" => (9/10:ℝ)

variable {f : Colour → ℝ} {n m j : ℕ}


theorem column_mean [NeZero n] (f : Colour → ℝ) (x : Fin n → Fin n → Colour) :
    Heat.sample n (Heat.sample 1 f) x = intervalMean n fun i => f (x i 0) := by
  rw [Heat.sample]
  simp only [sample_single,Fin.ofNat_val_eq_self]

theorem column_second [NeZero n] (f : Colour → ℝ) :
    ∑ x : Fin n → Fin n → Colour, w₀ x * Heat.sample n (Heat.sample 1 f) x ^ 2 =
      Period.row f n 0 := by
  let Y := fun x : Fin n → Fin n → Colour => intervalMean n fun i => f (x i 0)
  have he (x : Fin n → Fin n → Colour) (i : Fin n) : Y (translate i 0 x) = Y x := by
    simp only [Y,intervalMean,translate_apply,add_zero]
    exact congrArg ((n:ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addLeft i) (fun k => f (x k 0)))
  have hc (i : Fin n) :
      (∑ x : Fin n → Fin n → Colour, w₀ x * f (x i 0) * Y x) = Period.row f n 0 := by
    have hi := row_identity f (0:Fin n)
    rw [Fin.val_zero] at hi
    rw [hi,← Equiv.sum_comp (translate (-i) 0)]
    simp only [weight_translate,translate_apply,add_zero,neg_add_cancel,he]
    change _ = intervalMean n fun k => SpinTorus.correlation normalization f k (0:Fin n)
    simp only [SpinTorus.correlation,point_sum,intervalMean_sum,mul_intervalMean,Y]
  have hh : intervalMean n (fun i =>
      ∑ x : Fin n → Fin n → Colour, w₀ x * f (x i 0) * Y x) = Period.row f n 0 := by
    simp only [hc,intervalMean_const]
  rw [← hh,intervalMean_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [intervalMean_mul,mul_intervalMean,column_mean,sq,mul_assoc]

theorem line_exponential (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ s M : ℝ, 0 < s ∧ 0 < M ∧ ∀ n, 0 < n →
      rectField normalization f n n n 1 (s/√(A f n)) ≤ M ∧
      rectField normalization f n n n 1 (-s/√(A f n)) ≤ M := by
  obtain ⟨C,hC,hc⟩ := (short_square hf hv).rows hf hv
    (show 59/60 < (99/100:ℝ) by norm_num) (le_refl 0) (by norm_num)
  obtain ⟨H⟩ := torus
  obtain ⟨B,_,hB⟩ := all_scales hf hv (by norm_num : 29/30 < (1:ℝ))
  let R := fun n => C * A f n
  have hR (n : ℕ) (hn : 0 < n) : 0 < R n := mul_pos hC (mean_pos hf hv hn)
  have hu (n : ℕ) [NeZero n] : (∑ x : Fin n → Fin n → Colour,
      w₀ x * Heat.sample n (Heat.sample 1 f) x ^ 2) ≤ R n := by
    rw [column_second]
    exact (hc n 0 (NeZero.pos _)).1
  have hb (j n : ℕ) (hj : 0 < j) (hn : j ≤ n) :
      R j ≤ B*((n:ℝ)/j)^(1:ℝ)*R n := by
    exact (mul_le_mul_of_nonneg_left (hB j n hj hn) hC.le).trans_eq (by unfold R;ring)
  obtain ⟨s,M,hs,hM,h⟩ := column_exponential calibrated H hR hu hb (by norm_num)
  refine ⟨s / √C,M,by positivity,hM,fun n hn => ?_⟩
  let : NeZero n := ⟨hn.ne'⟩
  have he := h n hn
  simp only [lineField_eq,R,Real.sqrt_mul hC.le] at he
  rwa [div_div,← neg_div,div_div]

end Quench.Potts.Three.Magnetic
