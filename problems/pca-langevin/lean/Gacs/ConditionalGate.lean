import Gacs.UncertainInput

/-!
# A fault bound at the next gate array, conditional on a record

An erroneous query must encounter either a wrong input basis component
or a disturbed gate. The same weight is charged for either possibility.
The initial and final probabilities are unnormalized so conditioning
does not require a volume-dependent lower bound.
-/

open Finset
open scoped NNReal
noncomputable section
namespace Gacs.Hybrid.Circuit

variable {X Ω U : Type*} [DecidableEq X] [Fintype Ω] [DecidableEq Ω]
  (c : Circuit (Ket Ω)) (p : Input X Ω)

theorem from_record (n : ℕ) (B : Set Ω) (H : Finset U)
    (N : U → Finset X) (G : U → Finset ℕ) (z : U → ℝ≥0)
    (hz : ∀ u ∈ H, 1 ≤ z u) (hc : ∀ u ∈ H, ∀ i ∈ G u, i < n)
    (had : ∀ u ∈ H, (∑ i ∈ (N u).disjSum (G u),
      c.price p n i * ∏ w ∈ H with i ∈ (N w).disjSum (G w), z w) ≤ 1)
    (hpath : ∀ u ∈ H, ∀ a : ℕ → Ω, p.v (a 0) ≠ 0 → Disjoint (N u) (p.bad (a 0)) →
      (∀ i < n, Entry (c.actual i) (a i) (a (i+1)) ∨ Entry (c.ideal i) (a i) (a (i+1))) →
      (∀ i ∈ G u, Entry (c.ideal i) (a i) (a (i+1))) → a n ∉ B) :
    ‖select B (c.run ∅ ∅ p.v n)‖₊ ^ 2 ≤ ‖p.v‖₊ ^ 2 * (∏ u ∈ H, z u)⁻¹ ^ 2 := by
  classical
  let C := fun u => (N u).disjSum (G u)
  have hk (u : U) (hu : u ∈ H) (A D : Finset (X ⊕ ℕ)) (hd : Disjoint A D) (hA : C u ⊆ A) :
      (c.withInput p n B).amp A D = 0 := by
    have hN : N u ⊆ A.toLeft := by
      intro i hi
      exact mem_toLeft.mpr (hA (by simp [C,hi]))
    have hG : G u ⊆ A.toRight := by
      intro i hi
      exact mem_toRight.mpr (hA (by simp [C,hi]))
    have he : select B (c.run A.toRight D.toRight (p.part A.toLeft D.toLeft) n) = 0 := by
      ext b
      rw [select_apply]
      split
      · rename_i hb
        change c.run A.toRight D.toRight (p.part A.toLeft D.toLeft) n b = 0
        by_contra h
        obtain ⟨a, ha, hi, hp⟩ := c.path h
        obtain ⟨hv,hs⟩ := p.side hi
        refine hpath u hu a hv (hs.mono_left hN) (fun i h => c.entry_gate (hp i h))
          (fun i h => ?_) (by simpa [ha])
        have hh : i ∉ D.toRight :=
          fun h' => disjoint_left.mp hd (mem_toRight.mp (hG h)) (mem_toRight.mp h')
        simpa [gate,hh,hG h] using hp i (hc u hu i h)
      · rfl
    exact nnNorm_eq_zero.mpr he
  have h := (c.withInput p n B).weighted H C z hz had hk
  have hpos : 0 < ∏ u ∈ H, z u := prod_pos fun u hu => zero_lt_one.trans_le (hz u hu)
  rw [← mul_pow]
  apply pow_le_pow_left₀ zero_le
  rw [← div_eq_mul_inv,le_div_iff₀ hpos]
  have hl : (∅ : Finset (X ⊕ ℕ)).toLeft = ∅ := by ext; simp
  have hr : (∅ : Finset (X ⊕ ℕ)).toRight = ∅ := by ext; simp
  simpa [withInput,Input.part_empty,hl,hr] using h

end Gacs.Hybrid.Circuit
