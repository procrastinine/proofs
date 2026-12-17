import Kpz.ThermalCorrected.EndBall

/-!
# A one-site description of a boundary interaction

Detaching a fixed number of physical sites at either end puts an
arbitrary fixed-width end interaction in the class used in the
finite Fourier comparison. The position of each retained bond is
tracked exactly, so no additional phase appears in the wave.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

variable {w : ℕ} {b : Bool} {X : Joint α d (n+1)}

lemma detach_ends (η : Bond d) (he : m + w = n) (hh : Xᴴ = X)
    (hX : InBall (endSite b n) w X) :
    ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (_ : Nonempty γ)
      (Y : Joint γ d (m+1)) (f : Joint γ d (m+1) →⋆ₐ[ℂ] Joint α d (n+1)),
      Perturbation (endSite b m) Y (‖X‖ + w * ‖η.h‖) ∧
      free η α n + X = f (free η γ m + Y) ∧
      ∀ (i : Fin m) (j : Fin n), j.val = (if b then 0 else w) + i.val → ∀ A : Two d,
        siteHom α _ (place j A) = f (siteHom γ _ (place i A)) := by
  subst n
  induction w generalizing α with
  | zero =>
    refine ⟨α,inferInstance,inferInstance,inferInstance,X,StarAlgHom.id ℂ _,
      ⟨atEnd hX,hh,by simp⟩,rfl,?_⟩
    intro i j hj A
    have he : j = i := Fin.ext (by simpa using hj)
    rw [he];rfl
  | succ w ih =>
    obtain ⟨Y,hY,hb,hs,hf⟩ := end_step η hh hX
    obtain ⟨γ,_,_,_,Z,f,hz,he,hg⟩ := ih hY hs
    refine ⟨γ,inferInstance,inferInstance,inferInstance,Z,
      (addSite b (m+w+1)).toStarAlgHom.comp f,⟨hz.site,hz.herm,?_⟩,?_,?_⟩
    · refine hz.bound.trans ?_
      rw [Nat.cast_succ]
      linarith
    · rw [StarAlgHom.comp_apply,← he]
      exact hf.symm
    · intro i j hj A
      let k : Fin (m+w) := ⟨(if b then 0 else w)+i.val, by cases b <;> simp <;> omega⟩
      have hk : j.val = addStart b + k.val := by
        cases b <;> simp [k,addStart] at hj ⊢ <;> omega
      rw [StarAlgHom.comp_apply,← hg i k rfl A]
      exact (end_place A k j hk).symm

lemma CentralBlock.inner {i : ℕ → Fin (edges n)}
    (hi : CentralBlock i N (r+w)) (he : m+w=n) (b : Bool) :
    ∃ j : ℕ → Fin (edges m), CentralBlock j N r ∧ ∀ a < N,
      (i a).val = (if b then 0 else 2*w) + (j a).val := by
  let o := if b then 0 else 2*w
  have ho : o ≤ 2*w := by cases b <;> simp [o]
  let j := fun a => (⟨if a<N then (i a).val-o else 0, by
    split
    · rename_i ha
      have hs := hi.inside a ha
      unfold Inside edges at hs
      unfold edges
      omega
    · unfold edges
      omega⟩ : Fin (edges m))
  have hj (a : ℕ) (ha : a < N) : (i a).val = o + (j a).val := by
    have hs := (hi.inside a ha).1
    simp only [j,ite_eq_left ha]
    omega
  refine ⟨j,⟨?_,?_⟩,hj⟩
  · intro a ha
    have hs := hi.inside a ha
    have hl := hj a ha
    unfold Inside edges at hs ⊢
    omega
  · intro a ha
    have hl := hj a ha
    have ht := hj 0 (by omega)
    have hu := hi.step a ha
    omega

theorem View.of_end {X : Joint α d (edges n+1)} {i : ℕ → Fin (edges n)}
    (hi : CentralBlock i N (r+w)) (hw : w ≤ n) (hh : Xᴴ = X)
    (hX : InBall (endSite b (edges n)) (2*w) X) (hB : ‖X‖ ≤ B) (k : ℝ) :
    View η q (B+↑(2*w)*‖η.h‖) r N k (free η α (edges n)+X)
      (currentWave α η q i N k) := by
  let m := n-w
  have he : m+w=n := Nat.sub_add_cancel hw
  have hl : edges m+2*w=edges n := by unfold edges;omega
  obtain ⟨γ,_,_,_,Y,f,hy,hf,hg⟩ := detach_ends η hl hh hX
  obtain ⟨j,hj,hk⟩ := hi.inner he b
  refine ⟨γ,inferInstance,inferInstance,inferInstance,m,b,Y,j,f,
    ⟨hy.site,hy.herm,hy.bound.trans (add_le_add hB le_rfl)⟩,hj,hf,?_⟩
  rw [currentWave,plane,plane,map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [map_smul]
  exact congrArg (ph k (a:ℤ) • ·) (hg (j a) (i a) (hk a (mem_range.mp ha)) _)

end Kpz.ThermalTransport.FiniteRow

