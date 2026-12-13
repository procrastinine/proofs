module

public import Squeezing.WaveLocalizationConvolution

@[expose] public section

/-!
# From local errors to bounds on collective noise
-/

noncomputable section
namespace Squeezing.WaveLocalization
open Finset


open DiffuseSpin (Schur len len_abs)
variable {ι : Type*} [Fintype ι] [PseudoMetricSpace ι]
variable {C d s θ L M A B ε : ℝ}

omit [Fintype ι] in
theorem kernel_pow (s θ : ℝ) (i j : ι) :
    kernel s i j ^ θ = kernel (s*θ) i j := by
  rw [kernel,←Real.rpow_mul (radius_pos le_rfl j i).le,neg_mul,kernel]

omit [Fintype ι] in
theorem interpolate {x : ℝ} {i j : ι} (hx : 0 ≤ x) (hlo : x ≤ ε)
    (hhi : x ≤ B*kernel s i j) (ht : 0 ≤ θ) (hu : θ ≤ 1) :
    x ≤ ε^(1-θ)*B^θ*kernel (s*θ) i j := by
  have he := hx.trans hlo
  have hb := nonneg_of_mul_nonneg_left (hx.trans hhi) (kernel_pos s _ _)
  rw [mul_assoc,←kernel_pow,←Real.mul_rpow hb (kernel_nonneg _ _ _)]
  rcases hx.eq_or_lt with hz|hp
  · rw [←hz]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (hx.trans hhi) _)
  have hm := mul_le_mul (Real.rpow_le_rpow hx hlo (sub_nonneg.mpr hu))
    (Real.rpow_le_rpow hx hhi ht) (Real.rpow_nonneg hx _) (Real.rpow_nonneg he _)
  rwa [←Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at hm

theorem Growth.interpolate (g : Growth ι C d) (hs : d < s*θ) (ht : 0 ≤ θ) (hu : θ ≤ 1)
    (he : 0 ≤ ε) (hb : 0 ≤ B) {M : ι → ι → ℝ}
    (hlo : ∀ i j, |M i j| ≤ ε) (hhi : ∀ i j, |M i j| ≤ B*kernel s i j) :
    Schur (fun i j => |M i j|) (ε^(1-θ)*B^θ*volume C d (s*θ)) :=
  schur_bound (g.schur hs) (by positivity) (fun _ _ => abs_nonneg _)
    (fun i j => WaveLocalization.interpolate (abs_nonneg _) (hlo i j) (hhi i j) ht hu)

theorem Growth.exponential (g : Growth ι C d) (hs : d < s*θ) (ht : 0 ≤ θ)
    (hu : θ ≤ 1) {M : ι → ι → ℝ}
    (hlo : ∀ i j, |M i j| ≤ Real.exp (-A)) (hhi : ∀ i j, |M i j| ≤ Real.exp B*kernel s i j) :
    Schur (fun i j => |M i j|)
      (Real.exp (B*θ-A*(1-θ))*volume C d (s*θ)) := by
  have h := g.interpolate hs ht hu (Real.exp_pos _).le (Real.exp_pos _).le hlo hhi
  rw [←Real.exp_mul,←Real.exp_mul,←Real.exp_add,show -A*(1-θ)+B*θ=B*θ-A*(1-θ) by ring] at h
  exact h

theorem Growth.bond_source (g : Growth ι C d) (hs : d < s) (l : ι) :
    ∑ i, ∑ j, kernel s i j*(kernel s l i+kernel s l j) ≤ 2*volume C d s^2 := by
  have h := g.schur hs
  simp only [mul_add,sum_add_distrib]
  rw [two_mul,sq]
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_left (h.row l) h.positive)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (h.row i) (h.nonneg _ _)
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.row l) h.positive)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (h.column j) (h.nonneg _ _)

omit [PseudoMetricSpace ι] in
theorem collective {M : ι → ι → ℝ} (h : Schur (fun i j => |M i j|) C)
    (u v : ι → ℝ) :
    |∑ i, ∑ j, u i*M i j*v j| ≤ len u*(C*len v) := by
  let y i := ∑ j, |M i j| * |v j|
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, |u i| * y i := by
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs _ _).trans
      simp only [y,mul_sum,abs_mul,mul_assoc]
      exact le_rfl
    _ ≤ len u*len y := by
      rw [←sq_le_sq₀ (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
        (sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        (mul_nonneg (DiffuseSpin.len_pos _) (DiffuseSpin.len_pos _)),
        mul_pow,DiffuseSpin.len_sq,DiffuseSpin.len_sq]
      simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun i => |u i|) y
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (DiffuseSpin.len_pos _)
      simpa only [len_abs] using h.estimate (fun j => |v j|)

end Squeezing.WaveLocalization
