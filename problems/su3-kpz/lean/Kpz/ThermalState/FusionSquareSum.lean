import Kpz.ThermalState.FusionCentral

/-!
# The sum of squares of all incident transpositions

Adding a new last index changes every previous sum by one
transposition. Conjugating by that transposition reduces both
cross terms to the last Jucys--Murphy element.
-/

noncomputable section

open Equiv Finset
namespace Kpz.ThermalState.Fusion

variable {n : ℕ} {R : Type*} [Ring R]

def incident (S : Perm (Fin n) →* R) (s : Finset (Fin n)) (p : Fin n) :=
  ∑ r ∈ s.erase p, S (swap r p)

namespace Incident
variable (S : Perm (Fin n) →* R) {s : Finset (Fin n)} {p q : Fin n}

lemma insert (hq : q ∉ s) (hp : p ∈ s) :
    incident S (Insert.insert q s) p = incident S s p + S (swap p q) := by
  have he : q ≠ p := by rintro rfl; contradiction
  rw [incident,incident,erase_insert_of_ne he,sum_insert (fun h => hq (mem_erase.mp h).2),
    swap_comm q p,add_comm]

lemma conjugate (hq : q ∉ s) (hp : p ∈ s) :
    S (swap p q) * incident S s p * S (swap p q) =
      incident S s q - S (swap p q) := by
  rw [incident,incident,erase_eq_of_notMem hq,← sum_erase_add _ _ hp,add_sub_cancel_right,
    Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hrq : r ≠ q := by rintro rfl; exact hq (mem_erase.mp hr).2
  rw [← map_mul,← map_mul,swap_mul_swap_mul_swap (mem_erase.mp hr).1 hrq,swap_comm q r]

lemma square (hq : q ∉ s) (hp : p ∈ s) :
    incident S (Insert.insert q s) p ^ 2 = (incident S s p)^2 +
      incident S s q * S (swap p q) + S (swap p q) * incident S s q - 1 := by
  let W := S (swap p q)
  have hw : W * W = 1 := Couplings.swap_square S p q
  have he : incident S s q = W * incident S s p * W + W :=
    (eq_sub_iff_add_eq.mp (conjugate S hq hp)).symm
  rw [insert S hq hp,he]
  change (incident S s p + W)^2 = _ + _ * W + W * _ - 1
  rw [add_mul,mul_add W _ W,mul_assoc (W * _),hw,mul_one,← mul_assoc W,
    ← mul_assoc W W,hw,one_mul,pow_two,pow_two]
  noncomm_ring
  rw [hw]

lemma square_insert (hq : q ∉ s) :
    ∑ p ∈ Insert.insert q s, incident S (Insert.insert q s) p ^ 2 =
      (∑ p ∈ s, (incident S s p)^2) + 3*(incident S s q)^2 - (s.card:R) := by
  have e : incident S (Insert.insert q s) q = incident S s q := by
    rw [incident,incident,erase_insert hq,erase_eq_of_notMem hq]
  have e' : ∑ p ∈ s, S (swap p q) = incident S s q := by
    rw [incident,erase_eq_of_notMem hq]
  rw [sum_insert hq,e]
  rw [sum_congr rfl (fun p hp => square S hq hp)]
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    e',sum_const,nsmul_eq_mul,mul_one,pow_two]
  noncomm_ring

lemma linear_insert (hq : q ∉ s) :
    ∑ p ∈ Insert.insert q s, incident S (Insert.insert q s) p =
      (∑ p ∈ s, incident S s p) + 2 * incident S s q := by
  have e : incident S (Insert.insert q s) q = incident S s q := by
    rw [incident,incident,erase_insert hq,erase_eq_of_notMem hq]
  have e' : ∑ p ∈ s, S (swap p q) = incident S s q := by
    rw [incident,erase_eq_of_notMem hq]
  rw [sum_insert hq,e,sum_congr rfl (fun p hp => insert S hq hp),sum_add_distrib,e',two_mul]
  abel

/-- First and second power sums on any initial segment. -/
theorem moments (s : Finset (Fin n)) (hs : ∀ i ∈ s, ∀ j < i, j ∈ s) :
    (∑ p ∈ s, incident S s p) = ∑ p ∈ s, 2 * jucys S p ∧
    (∑ p ∈ s, (incident S s p)^2) = ∑ p ∈ s, (3 * (jucys S p)^2 - (p.val:R)) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert q s hq ih =>
    have hn : q ∉ s := fun h => (hq q h).false
    have he : s = Iio q := by
      ext j
      rw [mem_Iio]
      exact ⟨hq j,fun h => (mem_insert.mp (hs _ (mem_insert_self _ _) j h)).resolve_left h.ne⟩
    have h₀ : incident S s q = jucys S q := by rw [incident,erase_eq_of_notMem hn,he,jucys]
    obtain ⟨h₁,h₂⟩ := ih (by
      rw [he]
      exact fun i hi j hj => mem_Iio.mpr (hj.trans (mem_Iio.mp hi)))
    have hc : s.card = q.val := by rw [he,Fin.card_Iio]
    rw [linear_insert S hn,square_insert S hn,h₁,h₂,h₀,hc,sum_insert hn,sum_insert hn]
    exact ⟨add_comm _ _, by abel⟩

end Incident
end Kpz.ThermalState.Fusion
