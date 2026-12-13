import Kpz.Profile.ScatterWeightShape

/-!
# Highest vectors for two commuting families

A highest-weight space for the first family is stable under the
second one. Applying the ordinary highest-vector argument there
produces a simultaneous highest vector with two rectangular weights.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {W : Submodule ℂ (ι → ℂ)}

def extremalSpace (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ))
    (W : Submodule ℂ (ι → ℂ)) (w : Fin d → ℂ) : Submodule ℂ (ι → ℂ) where
  carrier := {v | v ∈ W ∧ Extremal X v w}
  zero_mem' := ⟨W.zero_mem, fun _ => by rw [mulVec_zero, smul_zero],
    fun _ _ _ => mulVec_zero _⟩
  add_mem' := by
    intro v u hv hu
    refine ⟨W.add_mem hv.1 hu.1, fun i => ?_, fun i j hij => ?_⟩
    · rw [mulVec_add, hv.2.diag, hu.2.diag, smul_add]
    rw [mulVec_add, hv.2.kill i j hij, hu.2.kill i j hij, add_zero]
  smul_mem' := by
    intro c v hv
    refine ⟨W.smul_mem c hv.1, fun i => ?_, fun i j hij => ?_⟩
    · rw [mulVec_smul, hv.2.diag, smul_comm]
    rw [mulVec_smul, hv.2.kill i j hij, smul_zero]

lemma extremalSpace_stable (hi : Independent X Y) (hs : Stable W Y) (w : Fin d → ℂ) :
    Stable (extremalSpace X W w) Y := by
  intro i j v hv
  refine ⟨hs i j v hv.1, fun k => ?_, fun k l hkl => ?_⟩
  · rw [mulVec_mulVec, (hi k k i j).eq, ← mulVec_mulVec, hv.2.diag k, mulVec_smul]
  rw [mulVec_mulVec, (hi k l i j).eq, ← mulVec_mulVec, hv.2.kill k l hkl, mulVec_zero]

lemma simultaneous_highest (hx : Brackets X X) (hy : Brackets Y Y) (hi : Independent X Y)
    (hw : W ≠ ⊥) (hs : Stable W X) (ht : Stable W Y) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ w z : Fin d → ℂ, Extremal X v w ∧ Extremal Y v z := by
  obtain ⟨v,hv,hv₀,w,h⟩ := highest_exists hx hs hw
  have hn : extremalSpace X W w ≠ ⊥ := by
    intro hh
    have he : v ∈ extremalSpace X W w := ⟨hv,h⟩
    rw [hh, Submodule.mem_bot] at he
    exact hv₀ he
  obtain ⟨u,hu,hu₀,z,hz⟩ := highest_exists hy (extremalSpace_stable hi ht w) hn
  exact ⟨u,hu.1,hu₀,w,z,hu.2,hz⟩

theorem simultaneous_rectangles [NeZero d] {n m : ℕ}
    (hx : Brackets X X) (hy : Brackets Y Y) (hi : Independent X Y)
    (hx' : Xᴴ = X) (hy' : Yᴴ = Y) (hxq : X*X = (((n:ℂ)/2)^2) • 1)
    (hyq : Y*Y = (((m:ℂ)/2)^2) • 1)
    (hw : W ≠ ⊥) (hs : Stable W X) (ht : Stable W Y) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ a b, a ≤ d ∧ b ≤ d ∧ a ≤ n ∧ b ≤ m ∧
      Extremal X v (centeredWeight n a) ∧ Extremal Y v (centeredWeight m b) := by
  obtain ⟨v,hv,hv₀,_,_,h₁,h₂⟩ := simultaneous_highest hx hy hi hw hs ht
  obtain ⟨a,ha,hn,hx₁⟩ := h₁.rectangular hx hx' hv₀ hxq
  obtain ⟨b,hb,hm,hy₁⟩ := h₂.rectangular hy hy' hv₀ hyq
  exact ⟨v,hv,hv₀,a,b,ha,hb,hn,hm,hx₁,hy₁⟩

end Kpz.Profile.Scatter
