import Kpz.Profile.ScatterSectorSignal

/-!
# Selection of the highest weights joined by a spin operator

For every covariant family, two sectors joined by a nonzero block
have highest weights differing by a root or by zero. This works for
arbitrary multiplicities and does not require a simple Casimir spectrum.
-/

noncomputable section

open Matrix Kpz.Lax Finset
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {μ ν : Fin d → ℂ} {x y : ι → ℂ}

namespace Sectors

def shift (i j : Fin d) : Fin d → ℝ := Pi.single j 1 - Pi.single i 1

lemma shift_sq (i j : Fin d) : shift i j ⬝ᵥ shift i j ≤ 2 := by
  by_cases h : i = j
  · subst j
    simp [shift]
  rw [shift,dotProduct_sub,dotProduct_single,dotProduct_single]
  simp [h,Ne.symm h]
  norm_num

lemma shift_diag (h : Brackets X Y) (hx : Extremal X x μ) (i j k : Fin d) :
    X k k *ᵥ Y i j *ᵥ x = (μ k + shift i j k : ℂ) • (Y i j *ᵥ x) := by
  rw [mulVec_mulVec,sub_eq_iff_eq_add.mp (h k k i j),add_mulVec,← mulVec_mulVec,hx.diag,
    mulVec_smul,add_smul,add_comm]
  congr 1
  by_cases h₁ : k = j
  · subst j
    by_cases h₂ : i = k
    · subst i
      simp [shift]
    simp [shift,h₂,Ne.symm h₂]
  by_cases h₂ : i = k
  · subst i
    simp [shift,h₁,neg_mulVec]
  simp [shift,h₁,h₂,Ne.symm h₂]

theorem selection (hb : Brackets X X) (hh : Xᴴ = X) (h : Brackets X Y)
    {i j : Fin d} (hz : P X ν * Y i j * P X μ ≠ 0) :
    ∃ k l : Fin d, ∀ r, ν r = (μ r + shift k l r : ℂ) := by
  obtain ⟨x,hx,he⟩ := detects hb hh h hz
  have hg := output_bracket hb hh h ν
  obtain ⟨k,l,hn,hk⟩ := highest_signal hg hx he
  let η := fun r => (μ r + shift k l r : ℂ)
  have hy : Extremal X (output X Y ν k l *ᵥ x) η :=
    ⟨shift_diag hg hx k l,hk⟩
  have hp : P X ν *ᵥ output X Y ν k l *ᵥ x = output X Y ν k l *ᵥ x := by
    rw [mulVec_mulVec,output,of_apply,← Matrix.mul_assoc,
      show P X ν * P X ν = P X ν from Columns.idem _]
  exact ⟨k,l,fun r => congrFun (highest_in hh hy hn hp).symm r⟩

theorem distance (hb : Brackets X X) (hh : Xᴴ = X) (h : Brackets X Y)
    {i j : Fin d} (hz : P X ν * Y i j * P X μ ≠ 0) :
    let w := (fun r => (ν r).re) - (fun r => (μ r).re)
    w ⬝ᵥ w ≤ 2 := by
  obtain ⟨k,l,he⟩ := selection hb hh h hz
  have hw : (fun r => (ν r).re) - (fun r => (μ r).re) = shift k l := by
    funext r
    simp [he r]
  change ((fun r => (ν r).re) - (fun r => (μ r).re)) ⬝ᵥ _ ≤ 2
  rw [hw]
  exact shift_sq _ _

end Sectors
end Kpz.Profile.Scatter
