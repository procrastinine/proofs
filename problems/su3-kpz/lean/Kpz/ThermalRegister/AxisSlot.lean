import Kpz.ThermalRegister.PoleOrder
import Kpz.Yangian.RootCoordinates

/-!
# Polynomial scattering factors in a root coordinate

The split Casimir increases by twice λ(k+q) in a forward step at
height k. A product over all heights below the width clears the
denominator of the corresponding rational phase. At the crossing
point the factors for unused heights equal one after removal of
a possible simple zero.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Filter Topology

variable {A B} {J : Type} [Fintype J]
  {S : PairSpectrum A (contra A) J} {d : ℕ}

namespace Axis

variable {κ δ q : ℝ} {s m n : ℕ}

/-- A nonzero normalizing constant for the factor at height n. -/
def base (δ q : ℝ) (n : ℕ) := if n + q = δ then δ else δ - (n + q)

def signGap (q : ℝ) (m n : ℕ) := if n < m then n + q else -(n + q)

def slot (κ δ q : ℝ) (m n : ℕ) (z : ℂ) :=
  (z / (Complex.I * κ) + (signGap q m n : ℂ)) / (base δ q n : ℂ)

def orderAt (δ q : ℝ) (m n : ℕ) : ℕ := if m ≤ n ∧ n + q = δ then 1 else 0

def residue (δ q : ℝ) (m n : ℕ) (t : ℝ) :=
  if m ≤ n ∧ n + q = δ then 1 else (δ*t + δ + signGap q m n) / base δ q n

lemma base_ne (hd : 0 < δ) : base δ q n ≠ 0 := by
  unfold base
  split
  · exact hd.ne'
  exact sub_ne_zero.mpr (Ne.symm (by assumption))

lemma slot_poly (κ δ q : ℝ) (m n : ℕ) : PolyScalar (slot κ δ q m n) := by
  unfold slot
  simp only [div_eq_mul_inv]
  exact ((PolyScalar.id.mul (PolyScalar.const _)).add (PolyScalar.const _)).mul
    (PolyScalar.const _)

lemma residue_cont (δ q : ℝ) (m n : ℕ) : Continuous (residue δ q m n) := by
  unfold residue
  split_ifs <;> fun_prop

lemma slot_factor (hl : 0 < κ) (hd : 0 < δ) (q : ℝ) (m n : ℕ) (t : ℝ) :
    slot κ δ q m n (Complex.I * (κ * δ:ℝ) * t + Complex.I * (κ * δ:ℝ)) =
      (t:ℂ)^(orderAt δ q m n) * residue δ q m n t := by
  have hl' : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hd' : (δ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have he : (Complex.I * (κ * δ:ℝ) * t + Complex.I * (κ * δ:ℝ)) /
      (Complex.I * κ) = (δ:ℂ) * t + δ := by
    push_cast
    field_simp
  rw [slot, he, orderAt, residue]
  split_ifs with h
  · rw [base, ite_eq_left h.2, signGap, ite_eq_right (not_lt.mpr h.1), h.2]
    push_cast
    field_simp
    ring
  · push_cast
    simp

lemma residue_unused (hm : m ≤ n) : residue δ q m n 0 = 1 := by
  rw [residue, signGap, ite_eq_right (not_lt.mpr hm), base]
  by_cases he : n + q = δ
  · simp [hm, he]
  simp only [he, and_false, ite_false, mul_zero, zero_add, ← sub_eq_add_neg,
    div_self (sub_ne_zero.mpr (Ne.symm he))]

lemma residue_used (hm : n < m) :
    residue δ q m n 0 = (δ + (n+q)) / base δ q n := by
  simp [residue,signGap,hm,not_le.mpr hm]

lemma residue_lower (hd : 0 < δ) (hq : 0 < q) (m n : ℕ) : 1 ≤ |residue δ q m n 0| := by
  rcases lt_or_ge n m with h | h
  · rw [residue_used h, abs_div, abs_of_pos (show 0 < δ + (n+q) by positivity)]
    apply (one_le_div (abs_pos.mpr (base_ne hd))).mpr
    unfold base
    split
    · rw [abs_of_pos hd]
      exact le_add_of_nonneg_right (by positivity)
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (n:ℝ) by positivity]
  rw [residue_unused h, abs_one]

def poly (κ δ q : ℝ) (s m : ℕ) (z : ℂ) := ∏ n ∈ range s, slot κ δ q m n z

def order (δ q : ℝ) (s m : ℕ) := ∑ n ∈ range s, orderAt δ q m n
def lead (δ q : ℝ) (s m : ℕ) (t : ℝ) := ∏ n ∈ range s, residue δ q m n t

lemma order_le (δ q : ℝ) (s m : ℕ) : order δ q s m ≤ 1 := by
  by_cases h : ∃ n ∈ range s, m ≤ n ∧ n + q = δ
  · obtain ⟨n,hn,hm,he⟩ := h
    rw [order, sum_eq_single_of_mem n hn, orderAt, ite_eq_left ⟨hm,he⟩]
    intro k _ hk
    apply ite_eq_right
    intro hk'
    apply hk
    exact_mod_cast add_right_cancel (hk'.2.trans he.symm)
  unfold order
  rw [sum_eq_zero]
  · exact Nat.zero_le _
  exact fun n hn => ite_eq_right (fun he => h ⟨n,hn,he⟩)

lemma poly_factor (hl : 0 < κ) (hd : 0 < δ) (q : ℝ) (s m : ℕ) (t : ℝ) :
    poly κ δ q s m (Complex.I * (κ * δ:ℝ) * t + Complex.I * (κ * δ:ℝ)) =
      (t:ℂ)^(order δ q s m) * lead δ q s m t := by
  simp only [poly, slot_factor hl hd, order, lead, prod_mul_distrib,
    prod_pow_eq_pow_sum, Complex.ofReal_prod]

lemma poly_step (hl : κ ≠ 0) (δ q : ℝ) (hs : m < s) (z : ℂ) :
    poly κ δ q s (m+1) z * (z - Complex.I * κ * (m+q:ℝ)) =
      poly κ δ q s m z * (z + Complex.I * κ * (m+q:ℝ)) := by
  have he : ∏ n ∈ (range s).erase m, slot κ δ q (m+1) n z =
      ∏ n ∈ (range s).erase m, slot κ δ q m n z := by
    refine prod_congr rfl fun n hn => ?_
    have hne := (mem_erase.mp hn).1
    simp only [slot,signGap,show n < m+1 ↔ n < m by omega]
  rw [poly,poly,← mul_prod_erase _ _ (mem_range.mpr hs),
    ← mul_prod_erase (range s) (fun n => slot κ δ q m n z) (mem_range.mpr hs),he,
    slot,slot,signGap,signGap,ite_eq_left (Nat.lt_succ_self m),ite_eq_right (lt_irrefl m)]
  push_cast
  have hl' := Complex.ofReal_ne_zero.mpr hl
  field_simp
  ring

lemma lead_cont (δ q : ℝ) (s m : ℕ) : Continuous (lead δ q s m) := by
  unfold lead
  exact continuous_finsetProd _ fun n _ => residue_cont δ q m n

lemma lead_lower (hd : 0 < δ) (hq : 0 < q) (s m : ℕ) : 1 ≤ |lead δ q s m 0| := by
  rw [lead, abs_prod]
  exact one_le_prod₀ (fun n _ => residue_lower hd hq m n)

lemma scalar_prod {ι : Type*} (f : ι → ℂ → ℂ) (T : Finset ι)
    (hf : ∀ i, PolyScalar (f i)) : PolyScalar (fun z => ∏ i ∈ T, f i z) := by
  choose p hp using hf
  exact ⟨∏ i ∈ T, p i, fun z => by simp [hp, Polynomial.eval_prod]⟩

lemma poly_poly (κ δ q : ℝ) (s m : ℕ) : PolyScalar (poly κ δ q s m) :=
  scalar_prod (slot κ δ q m) _ (slot_poly κ δ q m)

end Axis

end Kpz.ThermalRegister
