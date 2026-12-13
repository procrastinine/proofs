module

public import Squeezing.RadiusMixers
public import Squeezing.GraphEnergyTorusCubes

@[expose] public section

/-!
# Averages of translated blocks and the resulting short-range couplings
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open GraphEnergy.Torus (Point step cube cube_card step_neg)

section Translates

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]
variable {C : Finset Γ}

def uniformWeight (C : Finset Γ) (x : Γ) : ℝ :=
  if x ∈ C then (C.card:ℝ)⁻¹ else 0

def block (e : Fin N ≃ Γ) (C : Finset Γ) : Mat N :=
  Matrix.of fun i j => uniformWeight C (e i - e j)

omit [AddCommGroup Γ] in
theorem weight_sum (hc : C.Nonempty) : ∑ x, uniformWeight C x = 1 := by
  have hp : 0 < (C.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hc
  simp only [uniformWeight,←Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']

theorem block_averages (e : Fin N ≃ Γ) (hc : C.Nonempty) :
    Averages (block e C) (C.card:ℝ)⁻¹ := by
  have hp := Finset.card_pos.mpr hc
  have hn : 1 ≤ (C.card:ℝ) := by exact_mod_cast hp
  have hu : C.card ≤ N := (Finset.card_le_univ _).trans_eq
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin N))
  refine ⟨?_,?_,?_,?_,by positivity,inv_le_one_of_one_le₀ hn,?_⟩
  · intro i j
    simp only [block,Matrix.of_apply,uniformWeight]
    split <;> positivity
  · intro i
    exact (Fintype.sum_equiv (e.trans (Equiv.subLeft (e i))) _
      (uniformWeight C) (fun _ => rfl)).trans (weight_sum hc)
  · intro i
    exact (Fintype.sum_equiv (e.trans (Equiv.subRight (e i))) _
      (uniformWeight C) (fun _ => rfl)).trans (weight_sum hc)
  · intro i j
    simp only [block,Matrix.of_apply,uniformWeight]
    split <;> first | exact le_rfl | positivity
  · rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hu

theorem overlap_entry (A : Mat N) (i j : Fin N) :
    profile A 1 i j = ∑ k, A k i * A k j := by
  rw [profile,Matrix.mul_one,Matrix.mul_apply]
  rfl

theorem overlap_nonneg (ha : Averages A d) (i j : Fin N) :
    0 ≤ profile A 1 i j := by
  rw [overlap_entry]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (ha.nn _ _) (ha.nn _ _)

theorem overlap_rows (ha : Averages A d) (i : Fin N) : ∑ j, profile A 1 i j = 1 := by
  simp only [overlap_entry]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,ha.rows,mul_one,ha.cols]

omit [Fintype Γ] in
theorem overlap_support (e : Fin N ≃ Γ) (i j : Fin N)
    (h : profile (block e C) 1 i j ≠ 0) :
    ∃ x ∈ C, ∃ y ∈ C, e i - e j = x-y := by
  rw [overlap_entry] at h
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨e k-e j,?_,e k-e i,?_,by abel⟩
  · by_contra hn
    simp [block,uniformWeight,hn] at hk
  · by_contra hn
    simp [block,uniformWeight,hn] at hk

theorem overlap_count (e : Fin N ≃ Γ) (C : Finset Γ) (i j : Fin N) :
    profile (block e C) 1 i j =
      ((Finset.univ.filter (fun x => x-e i ∈ C ∧ x-e j ∈ C)).card:ℝ) / (C.card:ℝ)^2 := by
  rw [overlap_entry]
  have he : ∑ k, block e C k i * block e C k j =
      ∑ x, uniformWeight C (x-e i) * uniformWeight C (x-e j) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he]
  have hh (x : Γ) : uniformWeight C (x-e i) * uniformWeight C (x-e j) =
      if x-e i ∈ C ∧ x-e j ∈ C then ((C.card:ℝ)^2)⁻¹ else 0 := by
    by_cases hi : x-e i ∈ C <;> by_cases hj : x-e j ∈ C <;>
      simp [uniformWeight,hi,hj,sq]
  simp only [hh,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]

end Translates

variable {D L m : ℕ} [NeZero L]

def cubeAverage (e : Fin N ≃ Point D L) (m : ℕ) : Mat N := block e (cube D L m)

theorem cube_averages (e : Fin N ≃ Point D L) (hm : 0 < m) (hl : m ≤ L) :
    Averages (cubeAverage e m) ((m:ℝ)^D)⁻¹ := by
  have h : (cube D L m).Nonempty := Finset.card_pos.mp
    ((pow_pos hm D).trans_eq (cube_card D hl).symm)
  simpa only [cubeAverage,cube_card D hl,Nat.cast_pow] using block_averages e h

theorem step_difference (x y : Fin L) (hx : x.val < m) (hy : y.val < m) :
    step (x-y) < m := by
  rcases le_total y x with h | h
  · exact lt_of_le_of_lt (min_le_left _ _) (by rw [Fin.sub_val_of_le h]; omega)
  · rw [← neg_sub y x,step_neg]
    exact lt_of_le_of_lt (min_le_left _ _) (by rw [Fin.sub_val_of_le h]; omega)

/-- The overlap interaction is zero outside the periodic cube of radius `m-1`. -/
theorem cube_range (e : Fin N ≃ Point D L) (i j : Fin N)
    (h : profile (cubeAverage e m) 1 i j ≠ 0) (a : Fin D) :
    step ((e i-e j) a) < m := by
  obtain ⟨x,hx,y,hy,he⟩ := overlap_support (C:=cube D L m) e i j h
  rw [he,Pi.sub_apply]
  exact step_difference _ _ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx a)).2
    (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy a)).2

end Squeezing.Radius
