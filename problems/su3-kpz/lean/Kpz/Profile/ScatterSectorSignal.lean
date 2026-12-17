import Kpz.Profile.ScatterSectorSum
import Kpz.Profile.ScatterCovariant

/-!
# Detecting a transition on a highest vector

The joint kernel of the projected operators is stable. A nonzero block
therefore detects some highest vector in the source sector. Among its
nonzero outputs choose one of least degree. Every raising operator
annihilates it, since the commutator has still smaller degree.
-/

noncomputable section

open Matrix Kpz.Lax Finset
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {μ ν : Fin d → ℂ} {x y : ι → ℂ}

namespace Sectors

def output (X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) (ν : Fin d → ℂ) :=
  Matrix.of fun i j => P X ν * Y i j

lemma output_bracket (hb : Brackets X X) (hh : Xᴴ = X) (h : Brackets X Y)
    (ν : Fin d → ℂ) : Brackets X (output X Y ν) := by
  intro i j k l
  simp only [output,of_apply,← Matrix.mul_assoc,← (comm hb hh ν i j).eq]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← mul_sub,h]
  simp [mul_sub]

lemma detects (hb : Brackets X X) (hh : Xᴴ = X) (h : Brackets X Y)
    {i j : Fin d} (hz : P X ν * Y i j * P X μ ≠ 0) :
    ∃ x, Extremal X x μ ∧ ∃ i j, output X Y ν i j *ᵥ x ≠ 0 := by
  by_contra! he
  have hk := (output_bracket hb hh h ν).stable_kernel
  apply hz
  apply Matrix.ext_of_mulVec_single
  intro t
  have ht := Columns.mem (space X μ) (Pi.single t 1)
  have hm : P X μ *ᵥ Pi.single t 1 ∈ jointKernel (output X Y ν) :=
    ht _ (fun k l _ => hk k l) he
  rw [← mulVec_mulVec,zero_mulVec]
  exact hm i j

lemma highest_signal (h : Brackets X Y) (hx : Extremal X x μ)
    (he : ∃ i j, Y i j *ᵥ x ≠ 0) :
    ∃ (i j : Fin d), Y i j *ᵥ x ≠ 0 ∧ ∀ k l, l < k → X k l *ᵥ Y i j *ᵥ x = 0 := by
  classical
  let S := univ.filter fun p : Fin d × Fin d => Y p.1 p.2 *ᵥ x ≠ 0
  obtain ⟨i₀,j₀,h₀⟩ := he
  have hs : S.Nonempty := ⟨(i₀,j₀),mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  obtain ⟨⟨i,j⟩,hn,hm⟩ := exists_min_image S
    (fun p => (p.2.val : ℤ) - p.1.val) hs
  refine ⟨i,j,(mem_filter.mp hn).2,?_⟩
  intro k l hkl
  rw [mulVec_mulVec,sub_eq_iff_eq_add.mp (h k l i j),add_mulVec,
    ← mulVec_mulVec,hx.kill k l hkl,mulVec_zero,add_zero,sub_mulVec]
  have hl : (if k = j then Y i l else 0) *ᵥ x = 0 := by
    split
    next he =>
      by_contra hv
      have ha := hm (i,l) (mem_filter.mpr ⟨mem_univ _,hv⟩)
      dsimp at ha
      omega
    exact zero_mulVec _
  have hr : (if i = l then Y k j else 0) *ᵥ x = 0 := by
    split
    next he =>
      by_contra hv
      have ha := hm (k,j) (mem_filter.mpr ⟨mem_univ _,hv⟩)
      dsimp at ha
      omega
    exact zero_mulVec _
  rw [hl,hr,sub_zero]

end Sectors
end Kpz.Profile.Scatter
