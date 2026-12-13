module

public import Squeezing.WeakAxisPairsPath
public import Squeezing.WeakAxisTraceMultiplicity

@[expose] public section

/-!
# The weighted trace of the two-reversal source

The same variation inequality applies directly to the two-reversal
amplitudes of an arbitrary vector, without a support condition.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


open Trace (amplitude)
open HybridProduct (ket)
open GraphSpin.Quench (double double_iff)
variable {r : ℕ}

def source (v : Space N) (i j : Fin N) := if i=j then 0 else ‖amplitude v i j‖

theorem source_symm (v : Space N) (i j : Fin N) : source v i j = source v j i := by
  by_cases he : i = j
  · subst i; rfl
  have hh : double i j = double j i := (double_iff he j i).mpr (Or.inr ⟨rfl,rfl⟩)
  rw [source,source,ite_eq_right he,ite_eq_right (Ne.symm he),amplitude,amplitude,hh]

theorem source_mass (v : Space N) : ∑ i, ∑ j, source v i j^2 ≤ 2*‖v‖^2 := by
  refine le_trans ?_ (Trace.pair_bound v)
  rw [Trace.ordered,sum_filter,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases he : i = j <;> simp [source,he]

theorem source_shift (v : Space N) (hi : i ≠ j) (hk : i ≠ k) :
    |source v i j - source v i k| ≤
      2*‖amplitude (GraphSpin.singlet j k v) i j‖ := by
  let p := Equiv.swap j k
  have hh := (permute p).inner_map_map (ket (double i j)) (permute p v)
  have hp : permute p (permute p v) = v := by
    rw [←permute_mul]
    unfold p
    rw [Equiv.swap_mul_self]
    rfl
  rw [hp,Trace.transported,show p i = i from Equiv.swap_apply_of_ne_of_ne hi hk,
    show p j = k from Equiv.swap_apply_left j k] at hh
  rw [source,source,ite_eq_right hi,ite_eq_right hk,amplitude,amplitude,amplitude,
    GraphSpin.singlet_apply,inner_smul_right,inner_sub_right,←hh,norm_mul,norm_div,
    norm_one,Complex.norm_ofNat]
  linarith only [abs_norm_sub_norm_le (⟪ket (double i j),v⟫_ℂ) (⟪ket (double i k),v⟫_ℂ)]

theorem source_estimate (q : Fin (r+1) ≃ Fin N) (v : Space N) :
    Line.Estimate q (source v) (fun i e =>
      ‖amplitude (GraphSpin.singlet (q e.castSucc) (q e.succ) v) i (q e.castSucc)‖) :=
  ⟨source_symm v,fun _ _ hi hk => source_shift v hi hk⟩

theorem source_trace (hw : Regular W) (q : Fin (r+1) ≃ Fin N) {t : ℝ}
    (ht : 0 < t) (v : Space N) :
    ∑ i, ∑ j, |W i j| * ‖amplitude v i j‖^2 ≤
      (4/(N:ℝ)+4/t)*‖v‖^2 + 8*t*expval (links q) v := by
  have hh := Line.integrate hw (source_estimate q v) ht
  have he (i j : Fin N) : |W i j| * source v i j^2 = |W i j| * ‖amplitude v i j‖^2 := by
    by_cases h : i = j
    · subst j; simp [hw.hollow]
    rw [source,ite_eq_right h]
  simp only [he] at hh
  refine hh.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left (source_mass v) (by positivity)).trans_eq ?_
    ring
  rw [sum_comm,links_eval]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun e _ => Trace.fixed_bound (GraphSpin.singlet
      (q e.castSucc) (q e.succ) v) (q e.castSucc)) (by positivity)


theorem source_row (hw : Regular W) (v : Space N) (i : Fin N) :
    ‖∑ j, (W i j:ℂ)*amplitude v i j‖^2 ≤ ∑ j, |W i j| * ‖amplitude v i j‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have he : (∑ j, |W i j| * ‖amplitude v i j‖)^2 ≤
      (∑ j, |W i j|) * (∑ j, |W i j| * ‖amplitude v i j‖^2) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ => abs_nonneg _)
      (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    intro j _
    exact le_of_eq (by ring)
  exact he.trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => by positivity) (hw.rows i))

theorem polarized_trace (hw : Regular W) (q : Fin (r+1) ≃ Fin N) {t : ℝ}
    (ht : 0 < t) (ht' : t ≤ N) (v : Space N) :
    ‖⟪v,component Z W (plusX N)⟫_ℂ‖^2 ≤
      (N:ℝ)/2 * (‖v‖^2/t+t*expval (links q) v) := by
  let c := fun i => ∑ j, (W i j:ℂ)*amplitude v i j
  have he : ⟪component Z W (plusX N),v⟫_ℂ = (1/4:ℂ) * ∑ i, c i := by
    simp only [component,sum_apply,smul_apply,mul_apply_eq_comp,Trace.double_z,sum_inner,
      inner_smul_left,Complex.conj_ofReal,map_div₀,map_one,map_ofNat,c,amplitude,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hc : ‖∑ i, c i‖^2 ≤ (N:ℝ)*∑ i, ‖c i‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N => (1:ℝ)) (fun i => ‖c i‖)
  have hd : 4/(N:ℝ) ≤ 4/t := div_le_div_of_nonneg_left (by norm_num) ht ht'
  have hu := (sum_le_sum (s := univ) fun i _ => source_row hw v i).trans (source_trace hw q ht v)
  have hv : ∑ i, ‖c i‖^2 ≤ (4/t+4/t)*‖v‖^2+8*t*expval (links q) v :=
    hu.trans (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add hd le_rfl) (sq_nonneg _)) le_rfl)
  rw [←inner_conj_symm,Complex.norm_conj,he,norm_mul,norm_div,norm_one,Complex.norm_ofNat,mul_pow]
  have hz := hc.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  simp only [div_eq_mul_inv] at hz ⊢
  linarith only [hz]

end Pairs
end Squeezing.WeakAxis
