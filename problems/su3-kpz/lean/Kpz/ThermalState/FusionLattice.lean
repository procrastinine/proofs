import Kpz.ThermalState.Fusion

/-!
# Boundary behaviour and connectivity of the rectangular lattice
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


lemma horizontal_card (i : RowIndex d) : (H i).card ≤ 2 := by
  unfold H
  split
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)

lemma vertical_card (i : RowIndex d) : (V i).card ≤ 2 := by
  unfold V
  apply Finset.card_image_le.trans
  refine le_trans (Finset.card_le_card_of_injOn (t:=Finset.univ (α:=Bool))
      (fun b : Jet.Plane d => decide (b.val+1 = i.1.val))
      (fun _ _ => Finset.mem_univ _) ?_) (by simp)
  intro a ha b hb he
  simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at ha hb
  simp only [decide_eq_decide] at he
  exact Fin.ext (by omega)

lemma vertical_height (i : RowIndex d) :
    ∑ j ∈ V i, amplitude j.1 = 2 * amplitude i.1 - 2 := by
  rw [V,Finset.sum_image (by
    intro a _ b _ he
    exact congrArg Prod.fst he),Finset.sum_filter]
  unfold amplitude
  rw [Jet.Cauchy.neighbour_sum i.1 (fun r => r*(d-r)) (by simp) (by simp)]
  ring

lemma horizontal_next (a : Jet.Plane d) (n : ℕ) : (a,n+1) ∈ H (a,n) := by
  unfold H
  split <;> simp_all

lemma horizontal_prev (a : Jet.Plane d) (n : ℕ) : (a,n) ∈ H (a,n+1) := by
  simp [H]

lemma vertical_adj {a b : Jet.Plane d} (n : ℕ) (h : b.val+1 = a.val ∨ a.val+1 = b.val) :
    (b,n) ∈ V (a,n) :=
  Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

lemma origin {P : RowIndex d → Prop} (h : ∀ i, P i → ∀ j ∈ H i, P j)
    (i : RowIndex d) (hi : P i) : P (i.1,0) := by
  rcases i with ⟨a,n⟩
  induction n with
  | zero => exact hi
  | succ n ih => exact ih (h _ hi _ (horizontal_prev _ n))

lemma connected {P : RowIndex d → Prop}
    (hh : ∀ i, P i → ∀ j ∈ H i, P j)
    (hv : ∀ i, P i → ∀ j ∈ V i, P j)
    (i : RowIndex d) (hi : P i) : ∀ j, P j := by
  have h₀ : 0 < d-1 := (Nat.zero_le i.1.val).trans_lt i.1.isLt
  have hleft (a : Jet.Plane d) (ha : P (a,0)) : P (⟨0,h₀⟩,0) := by
    rcases a with ⟨l,hl⟩
    induction l with
    | zero => exact ha
    | succ l ih =>
      exact ih (Nat.lt_of_succ_lt hl) (hv _ ha _ (vertical_adj _ (Or.inl rfl)))
  have hbottom (b : Jet.Plane d) : P (b,0) := by
    rcases b with ⟨l,hl⟩
    induction l with
    | zero => exact hleft _ (origin hh i hi)
    | succ l ih =>
      exact hv _ (ih (Nat.lt_of_succ_lt hl)) _ (vertical_adj _ (Or.inr rfl))
  rintro ⟨b,n⟩
  induction n with
  | zero => exact hbottom _
  | succ n ih => exact hh _ ih _ (horizontal_next b n)

lemma lower_two {w : Field d} {m : ℝ} (hm : m ≤ 0)
    (hw : ∀ i u, m ≤ w i u) (S : Finset (RowIndex d)) (hS : S.card ≤ 2) (u : ℝ) :
    2*m ≤ ∑ j ∈ S, w j u := by
  have hc : (S.card:ℝ) ≤ 2 := by exact_mod_cast hS
  have hh := Finset.sum_le_sum (s:=S) (fun j _ => hw j u)
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  exact (mul_le_mul_of_nonpos_right hc hm).trans hh

lemma lower_equal {w : Field d} {m : ℝ} (hm : m ≤ 0)
    (hw : ∀ i u, m ≤ w i u) (S : Finset (RowIndex d)) (hS : S.card ≤ 2) (u : ℝ)
    (he : ∑ j ∈ S, w j u = 2*m) (i : RowIndex d) (hi : i ∈ S) :
    w i u = m := by
  have hc : (S.card:ℝ) ≤ 2 := by exact_mod_cast hS
  apply le_antisymm _ (hw i u)
  by_contra! ht
  have hh := Finset.sum_lt_sum (s:=S) (fun j _ => hw j u) ⟨i,hi,ht⟩
  rw [Finset.sum_const,nsmul_eq_mul,he] at hh
  exact hh.not_ge (mul_le_mul_of_nonpos_right hc hm)

end Kpz.ThermalState.Fusion
