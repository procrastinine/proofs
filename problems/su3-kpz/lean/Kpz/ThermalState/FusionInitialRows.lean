import Kpz.ThermalState.FusionSymmetricRow

/-!
# The tensor positions before a given box
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d n b m : ℕ}


variable {ψ : Cfg d (b*m) → ℂ}

lemma div_mono : Monotone (fun p : Fin (b*m) => p.divNat) :=
  fun _ _ h => Nat.div_le_div_right h

def rowSlots (m : ℕ) (r : Fin b) : Finset (Fin (b*m)) :=
  fibre (fun p : Fin (b*m) => p.divNat) r

lemma mem_rowSlots {r : Fin b} {p : Fin (b*m)} :
    p ∈ rowSlots m r ↔ p.divNat = r := mem_fibre

lemma row_size (r : Fin b) : (rowSlots m r).card = m := by
  have h := row_card (m:=m) (le_refl b) r
  rw [ite_eq_left r.isLt] at h
  exact h

def earlier (p : Fin (b*m)) := univ.filter fun q : Fin (b*m) => q.divNat ∈ Iio p.divNat

lemma earlier_subset (p : Fin (b*m)) : earlier p ⊆ Iio p := by
  intro q h
  exact mem_Iio.mpr (lt_of_not_ge fun he =>
    (mem_Iio.mp (mem_filter.mp h).2).not_ge (div_mono he))

lemma sum_earlier {V : Type*} [AddCommMonoid V] (p : Fin (b*m)) (f : Fin (b*m) → V) :
    ∑ r ∈ Iio p.divNat, ∑ q ∈ rowSlots m r, f q = ∑ q ∈ earlier p, f q :=
  sum_fiberwise_eq_sum_filter univ (Iio p.divNat) (fun q : Fin (b*m) => q.divNat) f

lemma earlier_size (p : Fin (b*m)) :
    (earlier p).card = m * p.divNat.val := by
  have h := sum_earlier p (fun _ => (1:ℕ))
  simpa [row_size,Fin.card_Iio,Nat.mul_comm] using h.symm

lemma own_size (p : Fin (b*m)) : (Iio p \ earlier p).card = p.modNat.val := by
  rw [card_sdiff_of_subset (earlier_subset p),Fin.card_Iio,earlier_size]
  change p.val - m * (p.val/m) = p.val % m
  have e := Nat.mod_add_div p.val m
  omega

lemma own_row (p : Fin (b*m)) (q : Fin (b*m)) (h : q ∈ Iio p \ earlier p) :
    q.divNat = p.divNat := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  exact le_antisymm (div_mono (mem_Iio.mp h₁).le) (le_of_not_gt fun hg =>
    h₂ (mem_filter.mpr ⟨mem_univ _,mem_Iio.mpr hg⟩))

end Kpz.ThermalState.Fusion
