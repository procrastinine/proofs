import Kpz.Profile.WaveExchangeOccupation
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# A Vandermonde sum for the trace on one exterior column
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


namespace Exterior
variable {n : ℕ} (w : Fin n ≃ WIdx d a) (ha : a ≤ d)

lemma count_card {k : ℕ} (hk : k ≤ a) :
    (univ.filter (fun x => count w ha x = k)).card =
    (d-a).choose k * a.choose (a-k) := by
  let S := (firstSubset ha).val
  have hS : S.card = a := (firstSubset ha).property
  have hc : Sᶜ.card = d-a := by rw [card_compl,Fintype.card_fin,hS]
  have he : ((powersetCard k Sᶜ) ×ˢ (powersetCard (a-k) S)).card =
      (d-a).choose k * a.choose (a-k) := by
    rw [card_product,card_powersetCard,card_powersetCard,hc,hS]
  rw [← he]
  apply card_bij fun x _ => ((w x).val \ S, (w x).val ∩ S)
  · intro x hx
    have hh : ((w x).val \ S).card = k := (mem_filter.mp hx).2
    have hi := card_sdiff_add_card_inter (w x).val S
    rw [(w x).property,hh] at hi
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,hh⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, by dsimp only; omega⟩⟩
  · intro x _ y _ h
    apply w.injective
    apply Subtype.ext
    simpa only [sdiff_union_inter] using congrArg (fun p : Finset (Fin d) × Finset (Fin d) =>
      p.1 ∪ p.2) h
  rintro ⟨O,I⟩ h
  obtain ⟨hO,hI⟩ := mem_product.mp h
  obtain ⟨hO,h₁⟩ := mem_powersetCard.mp hO
  obtain ⟨hI,h₂⟩ := mem_powersetCard.mp hI
  have hd : Disjoint O I :=
    disjoint_left.mpr fun _ ho hi => (mem_compl.mp (hO ho)) (hI hi)
  have hu : (O ∪ I).card = a := by
    rw [card_union_of_disjoint hd,h₁,h₂,Nat.add_sub_of_le hk]
  have h₃ : (O ∪ I) \ S = O := by
    ext x
    simp only [Finset.mem_sdiff,mem_union]
    have h₁ : x ∈ O → x ∉ S := fun h => mem_compl.mp (hO h)
    have h₂ : x ∈ I → x ∈ S := fun h => hI h
    tauto
  have h₄ : (O ∪ I) ∩ S = I := by
    ext x
    simp only [mem_inter,mem_union]
    have h₁ : x ∈ O → x ∉ S := fun h => mem_compl.mp (hO h)
    have h₂ : x ∈ I → x ∈ S := fun h => hI h
    tauto
  refine ⟨w.symm ⟨O ∪ I,hu⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · unfold count
    rw [Equiv.apply_symm_apply]
    exact (congrArg Finset.card h₃).trans h₁
  simp only [Equiv.apply_symm_apply,h₃,h₄]

theorem diag_trace (t : ℕ) :
    trace (diag w ha t) = ((t+d).choose a:ℂ) / ((t+a).choose a:ℂ) := by
  have h : ∀ x ∈ univ, count w ha x ∈ range (a+1) := by
    intro x _
    rw [mem_range,Nat.lt_succ_iff, count]
    exact (card_le_card sdiff_subset).trans_eq (w x).property
  have hn : ((t+a).choose a:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : a ≤ t+a)).ne'
  rw [diag,trace_diagonal,← sum_fiberwise_of_maps_to' h (coeff t),
    eq_div_iff hn,Finset.sum_mul]
  have he := Nat.add_choose_eq (d-a) (t+a) a
  rw [show d-a+(t+a)=t+d by omega,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j => (d-a).choose k * (t+a).choose j)] at he
  rw [he,Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hk' : k ≤ a := by simpa only [mem_range,Nat.lt_succ_iff] using hk
  rw [sum_const,nsmul_eq_mul,count_card w ha hk',coeff,Nat.cast_mul,Nat.cast_mul]
  have he' := Nat.choose_mul (n := t+a) (by omega : a-k ≤ a)
  rw [show t+a-(a-k) = t+k by omega,show a-(a-k)=k by omega] at he'
  have hh := congrArg Nat.cast (α := ℕ) (β := ℂ) he'
  rw [Nat.cast_mul, Nat.cast_mul] at hh
  have hk₀ : ((t+k).choose k:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ t+k)).ne'
  field_simp
  linear_combination ((d-a).choose k:ℂ) * hh

end Exterior


end Kpz.Profile.Scatter
