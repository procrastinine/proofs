module

public import Mbl.Heisenberg.Preparation.PairTest

/-!
# Size of the spectral test on the real axis

With the energy and velocity matrices scaled to norm at most 1/2, all
factors have modulus at most one. Thus the determinant bounds each
individual gap from below, including at a repeated eigenvalue.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

namespace Spectral

variable {n : ℕ} {x : Fin n → ℂ} {d : Fin n → ℂ} {a M : ℝ}

lemma norm_pairWeight (x : Fin n → ℂ) (i j : Fin n) :
    ‖pairWeight x (i,j)‖ = if i = j then 1 else ‖x i-x j‖ := by
  by_cases he : i = j <;> simp [pairWeight,he]

lemma vandermonde_sq (x : Fin n → ℂ) :
    ‖(vandermonde x).det‖^2 = ∏ p, ‖pairWeight x p‖ := by
  let g := fun i j : Fin n => if i < j then ‖x j - x i‖ else 1
  have hv : ‖(vandermonde x).det‖ = ∏ i, ∏ j, g i j := by
    rw [det_vandermonde,norm_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [norm_prod]
    simp only [g,← prod_filter]
    congr 1
    ext j
    simp
  rw [Fintype.prod_prod_type,sq,hv]
  conv_lhs => rhs; rw [prod_comm]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [norm_pairWeight]
  rcases lt_trichotomy i j with h|h|h
  · simp [g,h,h.ne,not_lt_of_ge h.le,norm_sub_rev (x j)]
  · simp [g,h]
  · simp [g,h,h.ne',not_lt_of_ge h.le]

lemma lower_product {α : Type*} [Fintype α] (f : α → ℂ) (ha : 0 ≤ a)
    (h : ∀ i, a ≤ ‖f i‖) : a ^ Fintype.card α ≤ ∏ i, ‖f i‖ := by
  rw [← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => ha) (fun i _ => h i)

lemma upper_product {α : Type*} [Fintype α] (f : α → ℂ) (h : ∀ i, ‖f i‖ ≤ 1) :
    ∏ i, ‖f i‖ ≤ 1 :=
  (prod_le_prod₀ (g := fun _ => 1) (fun _ _ => norm_nonneg _) (fun i _ => h i)).trans_eq
    (by simp)

lemma product_single {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℂ)
    (h : ∀ i, ‖f i‖ ≤ 1) (i : α) : ∏ j, ‖f j‖ ≤ ‖f i‖ := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  exact (prod_le_prod₀ (g := fun _ => 1) (fun _ _ => norm_nonneg _) (fun j _ => h j)).trans_eq
    (by simp)

lemma pair_ge (ha : a ≤ 1) (h : ∀ i j, i ≠ j → a ≤ ‖x i-x j‖) (p : Fin n × Fin n) :
    a ≤ ‖pairWeight x p‖ := by
  rcases p with ⟨i,j⟩
  rw [norm_pairWeight]
  split
  · exact ha
  · exact h i j ‹_›

lemma pair_le (h : ∀ i, ‖x i‖ ≤ 1/2) (p : Fin n × Fin n) :
    ‖pairWeight x p‖ ≤ 1 := by
  rcases p with ⟨i,j⟩
  rw [norm_pairWeight]
  split
  · exact le_rfl
  · linarith [norm_sub_le (x i) (x j),h i,h j]

/-- The exponent in the lower bound is cubic in the cluster size. -/
def degreeCost (n : ℕ) := n*n * (2*n + 1)

lemma prod_lower (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (hx : ∀ i j, i ≠ j → a ≤ ‖x i-x j‖) (hd : ∀ i j, i ≠ j → a ≤ ‖d i-d j‖) :
    a^degreeCost n ≤ (∏ i, ‖pairWeight x i‖)^(2*n) * ∏ i, ‖pairWeight d i‖ := by
  have hu := lower_product _ h0 (pair_ge h1 hx)
  have hv := lower_product _ h0 (pair_ge h1 hd)
  simp only [Fintype.card_prod,Fintype.card_fin] at hu hv
  rw [degreeCost,pow_mul,pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu _) hv (by positivity)
    (by positivity)

lemma prod_upper (hx : ∀ i, ‖x i‖ ≤ 1/2) (hd : ∀ i, ‖d i‖ ≤ 1/2)
    (i j : Fin n) (hij : i ≠ j) :
    (∏ p, ‖pairWeight x p‖)^(2*n) * ∏ p, ‖pairWeight d p‖ ≤
      min ‖x i-x j‖ ‖d i-d j‖ := by
  have hp := upper_product _ (pair_le hx)
  have hp' := pow_le_of_le_one (by positivity) hp
    (show 2*n ≠ 0 by have := i.isLt; omega)
  have hx' := product_single _ (pair_le hx) (i,j)
  have hd' := product_single _ (pair_le hd) (i,j)
  rw [norm_pairWeight,ite_eq_right hij] at hx' hd'
  exact le_min
    ((mul_le_of_le_one_right (by positivity) (upper_product _ (pair_le hd))).trans
      (hp'.trans hx'))
    ((mul_le_of_le_one_left (by positivity) (hp'.trans hp)).trans hd')

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Mat ι} {s : Finset ι}

namespace Frame

variable (f : Frame A)

lemma test_norm (B : Mat ι) (p : Fin n ≃ ↥s) :
    ‖test n (f.projection s) A B‖ =
      (∏ i, ‖pairWeight (fun j => (f.E (p j) : ℂ)) i‖)^(2*n) *
        ∏ i, ‖pairWeight (fun j => f.slope B (p j)) i‖ := by
  rw [f.test_eq B p,norm_mul,norm_prod,norm_pow,show 4*n=2*(2*n) by omega,pow_mul,
    vandermonde_sq]

lemma test_lower (hc : s.card = n) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a ≤ |f.E i-f.E j|)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a ≤ ‖f.slope B i-f.slope B j‖) :
    a^degreeCost n ≤ ‖test n (f.projection s) A B‖ := by
  let p := (Fintype.equivFinOfCardEq (α := ↥s) (by simpa using hc : Fintype.card ↥s = n)).symm
  rw [f.test_norm B p]
  have hne {i j : Fin n} (h : i ≠ j) : (p i).val ≠ (p j).val :=
    fun he => h (p.injective (Subtype.ext he))
  apply prod_lower h0 h1
  · intro i j hij
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hx _ (p i).property _ (p j).property (hne hij)
  · exact fun i j hij => hd _ (p i).property _ (p j).property (hne hij)

lemma slope_norm (B : Mat ι) (i : ι) : ‖f.slope B i‖ ≤ ‖B‖ :=
  (entry_le_opNorm _ _ _).trans_eq (coords_norm f.unit B)

lemma energy_le (i : ι) : ‖(f.E i:ℂ)‖ ≤ ‖A‖ := by
  have h := f.slope_norm A i
  rwa [slope,f.diag,realDiag,diagonal_apply_eq] at h

lemma test_upper (hc : s.card = n) (ha : ‖A‖ ≤ 1/2) (hb : ‖B‖ ≤ 1/2)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ‖test n (f.projection s) A B‖ ≤ min |f.E i-f.E j| ‖f.slope B i-f.slope B j‖ := by
  let p := (Fintype.equivFinOfCardEq (α := ↥s) (by simpa using hc : Fintype.card ↥s = n)).symm
  rw [f.test_norm B p]
  obtain ⟨k,hk⟩ := p.surjective ⟨i,hi⟩
  obtain ⟨l,hl⟩ := p.surjective ⟨j,hj⟩
  have hkl : k ≠ l := by rintro rfl; exact hij (congrArg Subtype.val (hk.symm.trans hl))
  have he := prod_upper (x := fun z => f.E (p z)) (d := fun z => f.slope B (p z))
    (fun z => (f.energy_le _).trans ha) (fun z => (f.slope_norm _ _).trans hb) k l hkl
  simpa only [hk,hl,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using he

end Frame

end Spectral

end Mbl.Heisenberg
