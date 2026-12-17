import Kpz.ThermalCorrected.ListWeight
import Kpz.ThermalState.BlockFreshRight

/-!
# Independent cells terminated by a long block

A cell ends at the first block with more than m sites. This ensures
the required spacing between successive selected edges. Unlike
stopping at a threshold for the cumulative length, the event that
a cell ends at a prescribed position is determined by its last block.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m n : ℕ} {q r : ℝ}

abbrev Cell (m : ℕ) := List (Fin m) × ℕ

namespace Cell

def blocks (x : Cell m) := x.1.map Fin.val ++ [x.2+m]
def size (x : Cell m) := span (blocks x) 0

lemma size_eq (x : Cell m) :
    size x = duration (fun j : Fin m => j.val+1) x.1 + (x.2+m+1) := by
  rw [size,blocks,span_append,span_eq,span,span,add_zero]
  congr 1
  induction x.1 with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,span,ih]
    simp [duration]

lemma lower (x : Cell m) : m + 1 ≤ size x := by rw [size_eq];omega

variable (L : Law)

def prob (x : Cell m) := L.product (blocks x)

theorem positive (x : Cell m) : 0 < prob L x := L.product_pos _

def short (L : Law) (m : ℕ) (z : ℝ) := ∑ j ∈ range m, L.w j * z^(j+1)

lemma short_one (m : ℕ) : short L m 1 = 1 - L.survival m := by
  simp [short,Law.survival]

lemma short_lt (m : ℕ) : short L m 1 < 1 := by
  have he := L.survival_nonneg (m+1)
  rw [L.decrease] at he
  rw [short_one]
  linarith only [L.wpos m,he]

theorem exponential_factor (z : ℝ) (x : Cell m) :
    prob L x * z^(size x) = weight (fun j : Fin m => L.w j.val*z^(j.val+1)) x.1 *
      (L.w (x.2+m)*z^(x.2+m+1)) := by
  rw [size_eq,prob,blocks,Law.product,List.map_append,List.prod_append,pow_add]
  simp only [List.map_singleton,List.prod_singleton]
  rw [mul_mul_mul_comm]
  congr 1
  induction x.1 with
  | nil => simp [duration,weight]
  | cons j js ih =>
    simp only [duration,weight,List.map_cons,List.sum_cons,List.prod_cons,pow_add] at *
    rw [mul_mul_mul_comm,ih]

lemma exponential_sum (hz : 0 ≤ q) (hl : short L m q < 1)
    (h : HasSum (fun j => L.w j*q^(j+1)) r) :
    HasSum (fun x : Cell m => prob L x*q^(size x))
      ((1-short L m q)⁻¹ * (r-short L m q)) := by
  have ht : HasSum (fun j : Fin m => L.w j.val*q^(j.val+1)) (short L m q) := by
    rw [short,← Fin.sum_univ_eq_sum_range]
    exact hasSum_fintype _
  have hu := list_mass (fun j : Fin m => mul_nonneg (L.wpos j.val).le
    (pow_nonneg hz _)) ht hl
  have hv : HasSum (fun j => L.w (j+m)*q^(j+m+1)) (r-short L m q) :=
    (hasSum_nat_add_iff' m).mpr h
  refine (independent (fun w => weight_nonneg (fun j : Fin m =>
    mul_nonneg (L.wpos j.val).le (pow_nonneg hz _)) w)
    (fun j => mul_nonneg (L.wpos (j+m)).le (pow_nonneg hz _)) hu hv).congr_fun ?_
  exact fun i => exponential_factor L q i

theorem normalized (m : ℕ) : HasSum (prob L (m:=m)) 1 := by
  have hh := exponential_sum L zero_le_one (short_lt L m)
    (r:=1) (by simpa using L.normalized)
  simpa only [one_pow,mul_one,inv_mul_cancel₀ (sub_pos.mpr (short_lt L m)).ne'] using hh

theorem exponential (m : ℕ) :
    ∃ x : ℝ, 1 < x ∧ Summable (fun w : Cell m => prob L w * x^(size w)) := by
  obtain ⟨z,hz,ht⟩ := L.exponential_moment
  have hc : ContinuousAt (short L m) 1 := by
    unfold short;fun_prop
  have hh : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x ∧ x < z ∧ short L m x < 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hz),
      mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds (short_lt L m)))] with x h h₁ h₂
    exact ⟨h,h₁,h₂⟩
  obtain ⟨x,hx,h₁,h₂⟩ := hh.exists
  have h₀ := zero_lt_one.trans hx
  have he : Summable (fun j => L.w j*x^(j+1)) :=
    ht.of_nonneg_of_le (fun j => mul_nonneg (L.wpos _).le (pow_nonneg h₀.le _))
      (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le h₁.le _) (L.wpos _).le)
  exact ⟨x,hx,(exponential_sum L h₀.le h₂ he.hasSum).summable⟩

end Cell

end Kpz.ThermalTransport.FiniteRow.Renewal
