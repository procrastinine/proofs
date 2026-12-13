module

public import Squeezing.GraphSpinSparseRowsMass

@[expose] public section

/-!
# Row concentration bounds for signed couplings
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {B X Z : Mat N} {C η q : ℝ}

/-- The strongest m couplings in a row carry at most a fixed
multiple of (m/N)^η in absolute mass. -/
def Rows (B : Mat N) (C η : ℝ) : Prop :=
  ∀ (i : Fin N) (I : Finset (Fin N)), ∑ j ∈ I, |B i j| ≤ C*((I.card:ℝ)/N)^η

theorem proportion_le (I : Finset (Fin N)) : (I.card:ℝ)/N ≤ 1 := by
  by_cases hn : N = 0
  · simp [hn]
  have h := card_le_univ I
  rw [Fintype.card_fin] at h
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)),one_mul]
  exact_mod_cast h

namespace Rows

variable {A D r : ℝ} (h : Rows B C η)
include h

theorem mass (i : Fin N) (I : Finset (Fin N)) :
    ∑ j ∈ I, |B i j| ≤ C/(N:ℝ)^η * (I.card:ℝ)^η := by
  refine (h i I).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity)]
  ring

theorem weaken (hc : 0 ≤ C) (hq : 0 ≤ q) (hu : q ≤ η) : Rows B C q :=
  fun i I => (h i I).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' (by positivity) (proportion_le I) hq hu) hc)

theorem enlarge (hc : C ≤ D) : Rows B D η :=
  fun i I => (h i I).trans (mul_le_mul_of_nonneg_right hc (by positivity))

theorem sub (hg : Rows X D η) : Rows (B-X) (C+D) η := by
  intro i I
  have hh := sum_le_sum (s:=I) fun j _ => abs_sub (B i j) (X i j)
  rw [sum_add_distrib] at hh
  rw [add_mul]
  exact hh.trans (add_le_add (h i I) (hg i I))

omit h in
theorem uniform (N : ℕ) (A : ℝ) (hη : 0 ≤ η) (hu : η ≤ 1) :
    Rows (A • GraphEnergy.uniform N) |A| η := by
  intro i I
  simp only [Matrix.smul_apply,smul_eq_mul,uniform_apply,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ)⁻¹),sum_const,nsmul_eq_mul]
  have hh := Real.rpow_le_rpow_of_exponent_ge' (by positivity) (proportion_le I) hη hu
  rw [Real.rpow_one] at hh
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hh (abs_nonneg A))

theorem center (A : ℝ) (hη : 0 ≤ η) (hu : η ≤ 1) :
    Rows (B-A • GraphEnergy.uniform N) (C+|A|) η :=
  h.sub (uniform N A hη hu)

theorem energy (hc : 0 ≤ C) (hu : η < 1/2) (i : Fin N) :
    ∑ j, (B i j)^2 ≤ squareConstant η*(C/(N:ℝ)^η)^2 := by
  have hb (j : Fin N) : |B i j| ≤ C/(N:ℝ)^η := by
    simpa using h.mass i {j}
  have hs := mass_square hu (by positivity : (0:ℝ) ≤ C/(N:ℝ)^η)
    (fun j => abs_nonneg (B i j)) (h.mass i) univ (by positivity) (fun j _ => hb j)
  simpa only [sq_abs,mul_assoc,←Real.rpow_add_of_nonneg (by positivity : (0:ℝ) ≤ C/(N:ℝ)^η)
    (weakExponent_pos (by linarith : η<1)).le (sub_nonneg.mpr (weakExponent_lt hu).le),
    add_sub_cancel,Real.rpow_two] using hs

theorem frobenius (hc : 0 ≤ C) (hu : η < 1/2) :
    frob B ≤ N*(squareConstant η*(C/(N:ℝ)^η)^2) := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,frob] using
    sum_le_sum (s:=univ) fun i _ => h.energy hc hu i

omit h in
private theorem powers (ha : 0 ≤ A) (hr : 0 ≤ r) (hη : 0 ≤ η) (hu : η < 1/2) :
    squareConstant η*(A*r)^weakExponent η*(A*r^η)^(2-weakExponent η) =
      (Real.sqrt (squareConstant η)*A*r^(1/2+η))^2 := by
  have hq := (weakExponent_pos (by linarith : η<1)).le
  have hd := sub_nonneg.mpr (weakExponent_lt hu).le
  have he : weakExponent η + η*(2-weakExponent η) = (1/2+η)*↑(2:ℕ) := by
    push_cast
    linear_combination weakExponent_mul (by linarith : η<1)
  rw [Real.mul_rpow ha hr,Real.mul_rpow ha (by positivity),←Real.rpow_mul hr,
    mul_pow,mul_pow,Real.sq_sqrt (squareConstant_pos hu).le,
    ←Real.rpow_mul_natCast hr,←he,Real.rpow_add_of_nonneg hr hq (mul_nonneg hη hd)]
  have hA : A^2 = A^weakExponent η*A^(2-weakExponent η) := by
    rw [←Real.rpow_add_of_nonneg ha hq hd,add_sub_cancel,Real.rpow_two]
  rw [hA]
  ring

theorem field_bound (hc : 0 ≤ C) (hη : 0 ≤ η) (hu : η < 1/2)
    (hs : B.IsSymm) (I : Finset (Fin N)) :
    ‖field B I‖ ≤ Real.sqrt (squareConstant η)*(C/(N:ℝ)^η)*(I.card:ℝ)^(1/2+η) := by
  let A := C/(N:ℝ)^η
  have ha : 0 ≤ A := by unfold A; positivity
  let f (i : Fin N) := |∑ j ∈ I, B i j|
  have hf (i : Fin N) : f i ≤ ∑ j ∈ I, |B i j| := abs_sum_le_sum_abs _ _
  have hl (L : Finset (Fin N)) : ∑ i ∈ L, f i ≤ A*I.card*(L.card:ℝ)^η := by
    apply (sum_le_sum (s:=L) fun i _ => hf i).trans
    rw [sum_comm]
    have hcol (j : Fin N) : ∑ i ∈ L, |B i j| ≤ A*(L.card:ℝ)^η := by
      simpa only [hs.apply j] using h.mass j L
    have hh := sum_le_sum (s:=I) fun j _ => hcol j
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh.trans_eq (by ring)
  have hh := mass_square hu (by positivity : (0:ℝ)≤A*I.card)
    (fun i => show 0 ≤ f i from abs_nonneg _) hl univ
    (by positivity : (0:ℝ)≤A*(I.card:ℝ)^η) (fun i _ => (hf i).trans (h.mass i I))
  apply le_of_sq_le_sq _ (by positivity)
  rw [field_sq]
  simpa only [f,sq_abs] using hh.trans_eq (powers ha (Nat.cast_nonneg I.card) hη hu)

theorem profile (hc : 0 ≤ C) (hη : 0 ≤ η) (hu : η < 1/2) (hs : B.IsSymm)
    (hr : 0 ≤ r) :
    Sparse.profile B ⌊r⌋₊ ≤ Real.sqrt (squareConstant η)*(C/(N:ℝ)^η)*r^(1/2+η) := by
  apply profile_le
  intro I hi
  exact (h.field_bound hc hη hu hs I).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ((Nat.cast_le.mpr hi).trans (Nat.floor_le hr))
      (by positivity)) (by positivity))

end Rows

end Squeezing.GraphSpin.Sparse
