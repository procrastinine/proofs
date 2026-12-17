import Kpz.ThermalCurrent.VertexRayLine

/-!
# Two-column weights from a grading

The number of boxes is even because a lowering has grade zero or one.
Dominance and the three possible entries of each fundamental weight
then force a pair of nested columns. This determines the two integer
coordinates of the spin graph.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir Kpz.Yangian.Columns
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace SymplecticFrame

variable {i j a b : Fin n} {k l p : J} {y z : Matrix (Fin d) Unit ℂ}
    (D : SymplecticFrame U δ) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fundamental n δ r) x)

private lemma initial (P : Fin n → Prop) (h : ∀ ⦃i j⦄, i ≤ j → P j → P i) :
    ∃ k ≤ n, ∀ i : Fin n, P i ↔ i.val < k := by
  classical
  by_cases hn : ∃ i, ¬ P i
  · obtain ⟨i,hi,hm⟩ := exists_min_image (univ.filter fun j => ¬ P j) Fin.val
      (by simpa [Finset.Nonempty] using hn)
    refine ⟨i.val,i.isLt.le,fun j => ⟨fun hj => ?_,fun hj => ?_⟩⟩
    · exact lt_of_not_ge fun he => (mem_filter.mp hi).2 (h he hj)
    by_contra he
    exact (not_le.mpr hj) (hm _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  push Not at hn
  exact ⟨n,le_rfl,fun i => iff_of_true (hn i) i.isLt⟩

private lemma heights (hd : 0 < δ) (ha : Antitone η)
    (hv : ∀ i, η i = 0 ∨ η i = δ ∨ η i = 2*δ) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧ η = fundamental n δ a + fundamental n δ b := by
  obtain ⟨a,ha',h₁⟩ := initial (fun i => δ < η i) (fun _ _ h h' => h'.trans_le (ha h))
  obtain ⟨b,hb',h₂⟩ := initial (fun i => 0 < η i) (fun _ _ h h' => h'.trans_le (ha h))
  have hab : a ≤ b := by
    by_contra! hl
    have h := (h₁ ⟨b,by omega⟩).mpr hl
    exact (lt_irrefl b) ((h₂ _).mp (hd.trans h))
  refine ⟨a,b,hab,hb',?_⟩
  funext i
  simp only [Pi.add_apply,fundamental,Columns.box,← h₁,← h₂]
  rcases hv i with h|h|h <;> rw [h] <;>
    split_ifs <;> norm_num <;> linarith

lemma grade (hδ : δ^2 = 1/2) {a : ℕ} (ha : a ≤ n) :
    (fun _ => δ) ⬝ᵥ fundamental n δ a = a / (2:ℝ) := by
  have h := Columns.count ha
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [dotProduct]
  simp only [fundamental,← mul_assoc,← pow_two,hδ,← Finset.mul_sum,← Nat.cast_sum,h]
  ring

include D in
lemma shape (ha : Antitone η)
    (hv : ∀ i, η i = 0 ∨ η i = δ ∨ η i = 2*δ)
    (hg : ∃ m : ℕ, (fun _ => δ) ⬝ᵥ η = (r:ℝ)-m) :
    ∃ u v, v ≤ u ∧ u ≤ r ∧ u+v ≤ n ∧ η = Columns.weight n δ u v := by
  obtain ⟨a,b,hab,hb,he⟩ := heights D.pos ha hv
  obtain ⟨m,hm⟩ := hg
  rw [he,dotProduct_add,grade D.norm (hab.trans hb),grade D.norm hb] at hm
  have hh : a+b+2*m = 2*r := by
    exact_mod_cast (show (a:ℝ)+b+2*m = 2*r by linarith)
  let u := r-m
  let v := u-a
  have h₁ : u-v = a := by unfold v u; omega
  have h₂ : u+v = b := by unfold v u; omega
  refine ⟨u,v,Nat.sub_le _ _,Nat.sub_le _ _,by omega,?_⟩
  rw [he]
  funext t
  rw [Columns.weight,Columns.row,h₁,h₂,Nat.cast_add,Pi.add_apply,fundamental,fundamental,mul_add]

include D H hx in
lemma grading_weight [NeZero n] (hr : r ≤ n)
    (hy : U.HasWeight Y η) (hn : Y ≠ 0) :
    ∃ m : ℕ, (fun _ => δ) ⬝ᵥ η = (r:ℝ)/2 - m := by
  have : Nonempty J := ⟨(D.long 0).choose⟩
  refine StringWeight.stable H.positive.ne' hx
    (fun ξ => ∃ m : ℕ, (fun _ => δ) ⬝ᵥ ξ = (r:ℝ)/2 - m)
    ⟨0,by rw [grade D.norm hr,Nat.cast_zero,sub_zero]⟩ ?_ hy hn
  rintro ξ k ⟨m,hm⟩
  rw [dotProduct_sub,hm]
  rcases D.grading k with h|h
  · exact ⟨m,by rw [h,sub_zero]⟩
  exact ⟨m+1,by rw [h,Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub]⟩

end SymplecticFrame
end Kpz.ThermalCurrent
