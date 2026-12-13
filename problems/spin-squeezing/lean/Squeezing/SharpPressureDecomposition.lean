module

public import Squeezing.SharpPressureModes

@[expose] public section

/-!
# Retaining the large spatial modes

For a centered real symmetric interaction, keep the eigenvectors
whose eigenvalues have magnitude greater than 1/128. Both the number
of retained modes and their contribution to the diagonal are bounded
by constants times the sum of squared couplings.
-/

noncomputable section
namespace Squeezing.SharpPressure

open GraphEnergy
open Finset hiding diag
open scoped Matrix

variable {N : ℕ} {T : Mat N} {D : ℝ}

structure Decomposition (T : Mat N) (D : ℝ) where
  small : Mat N
  keep : Finset (Fin N)
  mode : keep → Fin N → ℝ
  eigen : keep → ℝ
  frame : Sharp.Frame mode 1
  center : ∀ i, ∑ j, mode i j = 0
  size : (keep.card:ℝ) ≤ 128^2*frob T
  nonneg : 0 ≤ D
  bound : ∀ i, |eigen i| ≤ D
  cut : Small small
  diag_le : diag small ≤ diag T + 128*frob T
  frob_le : frob small ≤ frob T
  reconstruct : T = small + ∑ i, eigen i • Matrix.vecMulVec (mode i) (mode i)

def retained (d : Fin N → ℝ) := univ.filter fun i => 1/128 < |d i|

def residual (d : Fin N → ℝ) (i : Fin N) := if i ∈ retained d then 0 else d i

theorem retained_lt {d : Fin N → ℝ} {i : Fin N} (hi : i ∈ retained d) :
    1/128 < |d i| := (mem_filter.mp hi).2

theorem retained_size (d : Fin N → ℝ) : ((retained d).card:ℝ) ≤ 128^2 * ∑ i, d i^2 := by
  have h : ((retained d).card:ℝ) = ∑ _i ∈ retained d, (1:ℝ) := by simp
  rw [h,mul_sum]
  refine le_trans (b:=∑ i ∈ retained d, (128:ℝ)^2*d i^2) (sum_le_sum fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
  have hh := pow_le_pow_left₀ (by norm_num) (retained_lt hi).le 2
  rw [sq_abs] at hh
  linarith

theorem retained_mass (d : Fin N → ℝ) :
    ∑ i : retained d, |d i| ≤ 128 * ∑ i, d i^2 := by
  rw [←sum_subtype (retained d) (fun _ => Iff.rfl) (fun i => |d i|),mul_sum]
  refine le_trans (b:=∑ i ∈ retained d, (128:ℝ)*d i^2) (sum_le_sum fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))
  have hh := mul_le_mul_of_nonneg_left (retained_lt hi).le (abs_nonneg (d i))
  rw [←sq,sq_abs] at hh
  linarith

theorem residual_small (U : unitary (Mat N)) (d : Fin N → ℝ) :
    Small (spectral U (residual d)) := by
  have hb (i : Fin N) : |residual d i| ≤ 1/128 := by
    by_cases hi : i ∈ retained d
    · simp [residual,hi]
    simpa only [residual,hi,↓reduceIte] using
      le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact ⟨spectral_symm _ _,(spectral_lower _ _ _).mpr (fun i => (abs_le.mp (hb i)).1),
    (spectral_top _ _ _).mpr (fun i => (abs_le.mp (hb i)).2)⟩

theorem residual_split (U : unitary (Mat N)) (d : Fin N → ℝ) :
    spectral U d = spectral U (residual d) +
      ∑ i : retained d, d i • Matrix.vecMulVec (column U i) (column U i) := by
  rw [add_comm,←sub_eq_iff_eq_add,spectral_sub,columns_spectral,
    ←sum_subtype (retained d) (fun _ => Iff.rfl)
      (fun i => d i • Matrix.vecMulVec (column U i) (column U i))]
  conv_rhs => rw [retained,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : (128:ℝ)⁻¹ < |d i| <;> simp [residual,retained,hi]

theorem diag_modes {ι : Type} [Fintype ι] (v : ι → Fin N → ℝ) (e : ι → ℝ)
    (hv : ∀ i, ∑ j, v i j^2 = 1) :
    diag (∑ i, e i • Matrix.vecMulVec (v i) (v i)) ≤ ∑ i, |e i| := by
  simp only [diag,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,←sq]
  refine le_trans (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _) ?_
  rw [sum_comm]
  simp only [abs_mul,abs_pow,sq_abs,←Finset.mul_sum,hv,mul_one,le_refl]

theorem diag_split {A B : Mat N} (h : T = A+B) : diag A ≤ diag T + diag B := by
  rw [←sub_eq_iff_eq_add] at h
  rw [←h,diag,diag,diag,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply]
  exact abs_sub _ _

theorem decomposition_exists (hs : T.IsSymm) (hc : ∀ i, ∑ j, T i j = 0)
    (hD : 0 ≤ D) (hr : ∀ i, ∑ j, |T i j| ≤ D) : Nonempty (Decomposition T D) := by
  obtain ⟨U,d,rfl⟩ := spectral_exists hs
  have hm := (columns_frame U).restrict (retained d)
  refine ⟨spectral U (residual d),retained d,(fun i => column U i),(fun i => d i),hm,
    ?_,?_,hD,?_,residual_small U d,?_,?_,residual_split U d⟩
  · intro i
    exact centered_eigen hs hc (abs_pos.mp (lt_trans (by norm_num) (retained_lt i.property)))
      (columns_level U d i)
  · rw [spectral_frob]
    exact retained_size d
  · intro i
    exact bounded_eigen (columns_unit U i) hr (columns_level U d i)
  · refine (diag_split (residual_split U d)).trans (add_le_add_right ?_ _)
    rw [spectral_frob]
    exact (diag_modes _ _ hm.unit).trans (retained_mass d)
  · rw [spectral_frob,spectral_frob]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ retained d <;> simp [residual,hi,sq_nonneg]

end Squeezing.SharpPressure
