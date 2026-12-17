import Kpz.Yangian.OpenCriterion

/-!
# Derivative of the ordered sum for an arbitrary interaction

A bond sees one local pair, all sites to its left through a
commutator with the simultaneous second spin and all sites to its
right through the simultaneous first spin. This identity requires
no initial symmetry of the interaction.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

variable {d n : ℕ}

section OrderedSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : Fin n) {H : Matrix ι ι ℂ}
    {A B : Fin (n+1) → Matrix ι ι ℂ}

def Supported (H : Matrix ι ι ℂ) (A : Fin (n+1) → Matrix ι ι ℂ) : Prop :=
  ∀ x, x ≠ j.castSucc → x ≠ j.succ → adM H (A x) = 0

variable {j}

lemma Supported.local_ad (ha : Supported j H A) (x : Fin (n+1)) :
    adM H (A x) =
      (if x = j.castSucc then adM H (A j.castSucc) else 0) +
      (if x = j.succ then adM H (A j.succ) else 0) := by
  have he : j.castSucc ≠ j.succ := by intro h; simpa using congrArg Fin.val h
  by_cases hx : x = j.castSucc
  · rw [hx, ite_eq_left rfl, ite_eq_right he, add_zero]
  by_cases hy : x = j.succ
  · rw [hy, ite_eq_left rfl, ite_eq_right he.symm, zero_add]
  rw [ite_eq_right hx, ite_eq_right hy, ha x hx hy, zero_add]

lemma Supported.before (ha : Supported j H A) (y : Fin (n+1)) :
    adM H (∑ x ∈ Iio y, A x) =
      (if y = j.succ then adM H (A j.castSucc) else 0) +
      (if j.succ < y then adM H (A j.castSucc + A j.succ) else 0) := by
  rw [map_sum, Finset.sum_congr rfl (fun x _ => ha.local_ad x), Finset.sum_add_distrib]
  simp only [sum_ite_eq', mem_Iio, map_add]
  have he : j.succ.val = j.castSucc.val + 1 := rfl
  split_ifs <;> first | omega | simp

lemma Supported.derivative (ha : Supported j H A) (hb : Supported j H B) :
    adM H (∑ y, (∑ x ∈ Iio y, A x) * B y) =
    adM H (A j.castSucc * B j.succ) +
    (∑ x ∈ Iio j.castSucc, A x) * adM H (B j.castSucc + B j.succ) +
    adM H (A j.castSucc + A j.succ) * ∑ y ∈ Ioi j.succ, B y := by
  let P := fun y => ∑ x ∈ Iio y, A x
  have he : j.succ.val = j.castSucc.val + 1 := rfl
  have hp : P j.succ = A j.castSucc + P j.castSucc := by
    have hi : Iio j.succ = insert j.castSucc (Iio j.castSucc) := by
      ext x; simp only [mem_Iio, mem_insert]; omega
    dsimp only [P]
    rw [hi, sum_insert (by simp)]
  have hf : ∑ y, adM H (P y) * B y = adM H (A j.castSucc) * B j.succ +
      adM H (A j.castSucc + A j.succ) * ∑ y ∈ Ioi j.succ, B y := by
    simp only [P, ha.before, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hs : (univ.filter fun y => j.succ < y) = Ioi j.succ := by ext; simp
    rw [hs]
  have hg : ∑ y, P y * adM H (B y) =
      P j.castSucc * adM H (B j.castSucc) + P j.succ * adM H (B j.succ) := by
    rw [Finset.sum_congr rfl (fun y _ => congrArg (P y * ·) (hb.local_ad y))]
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change adM H (∑ y, P y * B y) =
      adM H (A j.castSucc * B j.succ) + P j.castSucc * adM H (B j.castSucc + B j.succ) + _
  simp only [map_sum, ad_mul, Finset.sum_add_distrib, hf, hg, hp, map_add, add_mul, mul_add]
  abel

end OrderedSum

variable [NeZero d]

def leak (h : Two d) (A : One d) : Two d := adM h (total A)

def bondTerm (h : Two d) (A B : One d) (j : Fin n) : ChainOp d (n+1) :=
  place j (adM h (A ⊗ₖ B)) +
  (∑ x ∈ Iio j.castSucc, loc x A) * place j (leak h B) +
  place j (leak h A) * ∑ x ∈ Ioi j.succ, loc x B

lemma supported_place (j : Fin n) (h : Two d) (A : One d) :
    Supported j (place j h) (fun x => loc x A) :=
  fun x h₀ h₁ => ad_eq_zero (comm_loc_iff x (place_away h₀ h₁ h) A)

lemma term_derivative (h : Two d) (A B : One d) (j : Fin n) :
    adM (place j h) (∑ y, (∑ x ∈ Iio y, loc x A) * loc y B) = bondTerm h A B j := by
  rw [(supported_place j h A).derivative (supported_place j h B), bondTerm, leak, leak,
    place_ad, place_ad, place_ad, place_kron, place_total, place_total]

variable {N : ℕ} {G : LieAlg N} (V : Rep G (Fin d)) {η : Bond d} {h : Two d}

lemma response_terms (he : η.h = toCfg h) (A : One d) (n : ℕ) :
    response V η A (n+1) =
    ∑ a, ∑ j : Fin n, bondTerm h (adM (V.T a) A) (V.T a) j := by
  rw [response, ordered, map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    HZ_bonds, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ad_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bond_at he, ← place_apply, ← ad_apply, term_derivative]

end Kpz.Yangian
