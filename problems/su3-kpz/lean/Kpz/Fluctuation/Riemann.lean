import Kpz.Fluctuation.VaryingTime

/-!
# Sampling left intervals on the fluctuation scale

An integral of the block ending at the origin uses the length
obtained by rounding down. For integer rescaled endpoints every
lattice cell contributes exactly its length times the block value.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open MeasureTheory

def cells (x : ℝ) (N : ℕ) := ⌊(N:ℝ)^2*x⌋₊

lemma cells_limit {x : ℝ} (hx : 0 ≤ x) : Tendsto (scale (cells x)) atTop (𝓝 x) := by
  rcases hx.eq_or_lt with he|he
  · subst x; unfold scale cells; simp
  have hn : Tendsto (fun N : ℕ => (N:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have h := (tendsto_nat_floor_div_atTop.comp (hn.atTop_mul_const he)).mul_const x
  rw [one_mul] at h
  refine h.congr' (.of_forall fun N => ?_)
  simp only [Function.comp_apply,scale,cells]
  rw [div_mul_eq_div_div,div_mul_cancel₀ _ he.ne']

def block (q : Mat (Fin d)) (N : ℕ) (x : ℝ) :=
  field q (leftStart (cells x)) (cells x) N

lemma block_strong (ht : trace q = 0) {x : ℝ} (hx : 0 ≤ x) :
    Strong (fun N => block q N x) :=
  strong_field (located_left ⟨_,cells_limit hx⟩) ⟨_,cells_limit hx⟩ ht

lemma block_measurable (q : Mat (Fin d)) (N : ℕ) : StronglyMeasurable (block q N) := by
  let F : ℕ → Hs d := fun m => (N:ℂ)⁻¹ • qL q (1-(m:ℤ)) m
  have hF : StronglyMeasurable F := StronglyMeasurable.of_discrete
  exact hF.comp_measurable (show Measurable (fun x => cells x N) by unfold cells; fun_prop)

lemma block_bound (hh : qᴴ = q) (ht : trace q = 0) {x y : ℝ} (hx : 0 ≤ x)
    (hy : x ≤ y) (N : ℕ) : ‖block q N x‖ ≤ Real.sqrt (y * chi q) := by
  have hc : 0 ≤ chi q := by
    by_cases hq : q = 0
    · simp [hq,chi]
    exact (chi_pos hh hq).le
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [block,field,norm_smul,mul_pow,norm_inv,Complex.norm_natCast,block_norm hh ht,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hc
  by_cases hn : N = 0
  · simpa [hn] using hx.trans hy
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)]
  exact (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^2*x)).trans
    (mul_le_mul_of_nonneg_left hy (sq_nonneg _))

lemma block_dominated (hh : qᴴ = q) (ht : trace q = 0) (R : ℝ) :
    Dominated (volume.restrict (Set.Ioc 0 R)) (block q) (fun _ => Real.sqrt (R * chi q)) := by
  refine ⟨integrableOn_const (by simp),fun N => (block_measurable q N).aestronglyMeasurable,
    fun N => ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact block_bound hh ht hx.1.le hx.2 N
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact block_strong ht hx.1.le

lemma floor_integral (F : ℕ → Hs d) (m : ℕ) :
    (∫ y in (0:ℝ)..m, F ⌊y⌋₊) = ∑ i ∈ range m, F i := by
  have he (i : ℕ) : (fun y => F ⌊y⌋₊) =ᵐ[volume.restrict (Set.Ico (i:ℝ) ↑(i+1:ℕ))]
      (fun _ => F i) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
    rw [(Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hy.1)).mpr ⟨hy.1,by simpa using hy.2⟩]
  have hle (i : ℕ) : (i:ℝ) ≤ ↑(i+1:ℕ) := by simp
  have hi (i : ℕ) : IntervalIntegrable (fun y => F ⌊y⌋₊) volume (i:ℝ) ↑(i+1:ℕ) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (hle i)]
    exact (integrableOn_const (by simp)).congr (he i).symm
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun i => (i:ℝ))
    (n := m) (fun i _ => hi i)
  rw [Nat.cast_zero] at h
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_of_le (hle i),← integral_Ico_eq_integral_Ioc,
    integral_congr_ae (he i),setIntegral_const,Measure.real,Real.volume_Ico]
  simp

lemma scaled_floor (F : ℕ → Hs d) (N R : ℕ) (hn : 0 < N) :
    (∫ x in Set.Ioc 0 (R:ℝ), F ⌊(N:ℝ)^2*x⌋₊) =
      ((N:ℝ)^2)⁻¹ • ∑ j ∈ range (N^2*R), F j := by
  rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg _),
    intervalIntegral.integral_comp_mul_left (fun y => F ⌊y⌋₊) (by positivity : (N:ℝ)^2 ≠ 0),
    mul_zero,← show ((N^2*R:ℕ):ℝ) = (N:ℝ)^2*R by simp,floor_integral]

end Kpz.Fluctuation
