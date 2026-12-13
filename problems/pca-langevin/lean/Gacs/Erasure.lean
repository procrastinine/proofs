import Gacs.CA

/-!
# Information remaining after deleting random coordinates

Suppose the information `F S` in each set of coordinates has a sum
of single-site losses at least `a * F S`. Average first over sets
of each fixed size. On deleting a uniformly chosen site the next
average falls by at least a fraction `a / S.card`. The final bound
is linear in the expected number of erased sites.
-/

noncomputable section
open Finset

namespace Gacs.Erasure

variable {I : Type*} [DecidableEq I]

def Factors (U : Finset I) (F : Finset I → ℝ) (a : ℝ) :=
  ∀ S ⊆ U, a * F S ≤ ∑ x ∈ S, (F S - F (S.erase x))

theorem double (U : Finset I) (F : Finset I → ℝ) (k : ℕ) :
    ∑ S ∈ U.powersetCard (k+1), ∑ x ∈ S, F (S.erase x) =
      ((U.card-k : ℕ) : ℝ) * ∑ T ∈ U.powersetCard k, F T := by
  have he : ∑ T ∈ U.powersetCard k, ∑ _x ∈ U \ T, F T =
      ((U.card-k : ℕ) : ℝ) * ∑ T ∈ U.powersetCard k, F T := by
    rw [mul_sum]
    apply sum_congr rfl
    intro T ht
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hs, hk]
  rw [← he, sum_sigma' (σ := fun _ => I) _ _ _, sum_sigma' (σ := fun _ => I) _ _ _]
  refine sum_bij' (fun p _ => ⟨p.1.erase p.2,p.2⟩)
      (fun p _ => ⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s,x⟩ hp
    obtain ⟨hs,hx⟩ := mem_sigma.mp hp
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hs
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset x s).trans hu,by rw [card_erase_of_mem hx, hc, Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨hu hx,notMem_erase _ _⟩⟩
  · rintro ⟨s,x⟩ hp
    obtain ⟨hs,hx⟩ := mem_sigma.mp hp
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hs
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hx' hu,by rw [card_insert_of_notMem hn,hc]⟩,mem_insert_self _ _⟩
  · rintro ⟨s,x⟩ hp
    have hx : x ∈ s := (mem_sigma.mp hp).2
    simp only [insert_erase hx]
  · rintro ⟨s,x⟩ hp
    have hx : x ∉ s := (mem_sdiff.mp (mem_sigma.mp hp).2).2
    simp only [erase_insert hx]
  · exact fun _ _ => rfl

theorem drop {U : Finset I} {F : Finset I → ℝ} {a : ℝ} (hf : Factors U F a) (k : ℕ) :
    ((U.card-k : ℕ) : ℝ) * ∑ T ∈ U.powersetCard k, F T ≤
      ((k:ℝ)+1-a) * ∑ S ∈ U.powersetCard (k+1), F S := by
  rw [← double, mul_sum]
  apply sum_le_sum
  intro S hs
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp hs
  have h := hf S hu
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hc, Nat.cast_add, Nat.cast_one] at h
  linarith

theorem stop {U : Finset I} {G : Finset I → ℝ} {a : ℝ}
    (hu : a ≤ 1) (hf : Factors U G a) (hG : G U ≤ 0) {k : ℕ} (hk : k ≤ U.card) :
    ∑ s ∈ U.powersetCard k, G s ≤ 0 := by
  induction hk using Nat.decreasingInduction with
  | self => simpa [powersetCard_self] using hG
  | of_succ k hk ih =>
    have h₁ := drop hf k
    have h₂ : 0 ≤ (k:ℝ)+1-a := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h₃ : 0 < ((U.card-k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    exact nonpos_of_mul_nonpos_right (h₁.trans (mul_nonpos_of_nonneg_of_nonpos h₂ ih)) h₃

def comparison (U : Finset I) (F : Finset I → ℝ) (a : ℝ) (S : Finset I) :=
  U.card * F S - (U.card - a*((U.card:ℝ)-S.card)) * F U

theorem comparison_factors {U : Finset I} {F : Finset I → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hu : a ≤ 1) (hF : 0 ≤ F U) (hf : Factors U F a) :
    Factors U (comparison U F a) a := by
  intro S hs
  have he (x : I) (hx : x ∈ S) :
      comparison U F a S - comparison U F a (S.erase x) =
        U.card * (F S - F (S.erase x)) - a * F U := by
    have hm := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    unfold comparison
    rw [card_erase_of_mem hx, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [sum_congr rfl he, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hf S hs) (Nat.cast_nonneg (α := ℝ) U.card)
  have hd : 0 ≤ (U.card:ℝ) - S.card := sub_nonneg.mpr (by exact_mod_cast card_le_card hs)
  unfold comparison
  linarith only [h₁, mul_nonneg (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hu)) hd) hF]

theorem exchangeable {U : Finset I} {F : Finset I → ℝ} {a b : ℝ}
    (hU : U.Nonempty) (ha : 0 ≤ a) (hu : a ≤ 1) (hF : 0 ≤ F U)
    (hf : Factors U F a) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (ht : ∑ S ∈ U.powerset, w S.card = 1)
    (he : b * U.card ≤ ∑ S ∈ U.powerset, w S.card * ((U.card:ℝ) - S.card)) :
    ∑ S ∈ U.powerset, w S.card * F S ≤ (1 - a*b) * F U := by
  have hp : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hU
  have h₁ := comparison_factors ha hu hF hf
  have h₂ : comparison U F a U ≤ 0 := by simp [comparison]
  have h₃ : ∑ S ∈ U.powerset, w S.card * comparison U F a S ≤ 0 := by
    rw [sum_powerset]
    apply sum_nonpos
    intro k hk
    have he' (S : Finset I) (hS : S ∈ U.powersetCard k) :
        w S.card * comparison U F a S = w k * comparison U F a S := by
      rw [(mem_powersetCard.mp hS).2]
    rw [sum_congr rfl he', ← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (hw k) (stop hu h₁ h₂ (Nat.le_of_lt_succ (mem_range.mp hk)))
  have h₄ (S : Finset I) (_hs : S ∈ U.powerset) :
      w S.card * comparison U F a S =
        U.card * (w S.card * F S) - U.card * F U * w S.card +
          (a * F U) * (w S.card * ((U.card:ℝ) - S.card)) := by
    unfold comparison
    ring
  rw [sum_congr rfl h₄, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, ht, mul_one] at h₃
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [h₃, mul_le_mul_of_nonneg_left he (mul_nonneg ha hF)]

def coins (b : ℝ) (n k : ℕ) := (1-b)^k * b^(n-k)

theorem normalized (b : ℝ) (U : Finset I) :
    ∑ S ∈ U.powerset, coins b U.card S.card = 1 := by
  have h := prod_add (fun _ : I => 1-b) (fun _ => b) U
  simp only [prod_const, sub_add_cancel, one_pow] at h
  refine Eq.trans ?_ h.symm
  apply sum_congr rfl
  intro S hs
  rw [card_sdiff_of_subset (mem_powerset.mp hs)]
  rfl

theorem missing (b : ℝ) (S : Finset I) (x : I) (hx : x ∉ S) :
    ∑ T ∈ (insert x S).powerset, (if x ∈ T then 0 else coins b (insert x S).card T.card) = b := by
  rw [sum_powerset_insert hx]
  simp only [mem_insert_self, ↓reduceIte, sum_const_zero, add_zero]
  conv_rhs => rw [← mul_one b, ← normalized b S, mul_sum]
  apply sum_congr rfl
  intro T ht
  have hu := mem_powerset.mp ht
  have hn : x ∉ T := fun h => hx (hu h)
  have hcard := card_le_card hu
  rw [ite_eq_right hn, card_insert_of_notMem hx]
  unfold coins
  rw [show S.card+1-T.card = S.card-T.card+1 by omega, pow_succ]
  ring

theorem expected (b : ℝ) (U : Finset I) :
    ∑ S ∈ U.powerset, coins b U.card S.card * ((U.card:ℝ) - S.card) = b * U.card := by
  let f (S : Finset I) (x : I) := if x ∈ S then (0:ℝ) else coins b U.card S.card
  have h₁ (S : Finset I) (hS : S ∈ U.powerset) :
      coins b U.card S.card * ((U.card:ℝ) - S.card) = ∑ x ∈ U, f S x := by
    have he : U.filter (fun x => x ∉ S) = U \ S := by ext; simp
    have hs := mem_powerset.mp hS
    unfold f
    have eq := sum_filter (s := U) (fun x => x ∉ S) (fun _ => coins b U.card S.card)
    rw [he,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,
      Nat.cast_sub (card_le_card hs),mul_comm] at eq
    simpa only [ite_not] using eq
  have h₂ (x) (hx : x ∈ U) : ∑ S ∈ U.powerset, f S x = b := by
    simpa only [f,insert_erase hx] using missing b (U.erase x) x (notMem_erase _ _)
  rw [sum_congr rfl h₁,sum_comm,sum_congr rfl h₂,sum_const,nsmul_eq_mul,mul_comm]

theorem independent {U : Finset I} {F : Finset I → ℝ} {a b : ℝ}
    (hU : U.Nonempty) (ha : 0 ≤ a) (hu : a ≤ 1) (hF : 0 ≤ F U)
    (hf : Factors U F a) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∑ S ∈ U.powerset, coins b U.card S.card * F S ≤ (1 - a*b) * F U :=
  exchangeable hU ha hu hF hf (coins b U.card)
    (fun _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr hb') _) (pow_nonneg hb _))
    (normalized b U) (expected b U).ge

end Gacs.Erasure
