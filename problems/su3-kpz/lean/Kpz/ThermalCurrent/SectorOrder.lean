import Kpz.ThermalCurrent.AdjointBlock

/-!
# Independence of the order of auxiliary sectors

On a multiplicity-free register each irreducible equivariant projection
occurs in any decomposition. In particular a bound on the time to
reach the scalar sector is valid with any choice of labels.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.ThermalCurrent

namespace SectorOrder

variable {α : Type} [Fintype α] [DecidableEq α]
  {N : ℕ} {G : LieAlg N} {A : Rep G α} (P Q : LaxData.Sectors A.T)
  {i j : Fin (P.k+1)} {a : Fin (Q.k+1)}

theorem unique (h : P.P i = P.P j) : i = j := by
  by_contra hne
  have hz := P.orth i j hne
  rw [h,P.idem] at hz
  exact P.nonzero _ hz

theorem fixed {X : Matrix α α ℂ} (hn : Q.P a (P.P i X) ≠ 0)
    (Y : Matrix α α ℂ) : Q.P a (P.P i Y) = P.P i Y := by
  have hc : Covariant A (Q.P a) := Q.equivariant a
  obtain ⟨c,he⟩ := hc.diagonal P i
  have h₀ : c ≠ 0 := fun h => hn (by rw [he,h,zero_smul])
  apply smul_right_injective _ h₀
  change c • Q.P a (P.P i Y) = c • P.P i Y
  rw [← map_smul,← he,Q.P_idem]

theorem agree {X : Matrix α α ℂ} (hn : Q.P a (P.P i X) ≠ 0) : Q.P a = P.P i := by
  have hp : Covariant A (P.P i) := P.equivariant i
  have hq : Covariant A (Q.P a) := Q.equivariant a
  have hn' : P.P i (Q.P a X) ≠ 0 := (hp.interchange hq P X).symm ▸ hn
  refine LinearMap.ext fun Y => ?_
  exact (fixed Q P hn' Y).symm.trans ((hp.interchange hq P Y).trans (fixed P Q hn Y))

theorem match_exists (i : Fin (P.k+1)) : ∃ a, Q.P a = P.P i := by
  by_contra! h
  apply P.nonzero i
  refine LinearMap.ext fun X => ?_
  rw [← Q.sum_apply (P.P i X)]
  exact sum_eq_zero (fun a _ => by_contradiction fun hn => h a (agree P Q hn))

theorem zero : Q.P 0 = P.P 0 := by
  apply LinearMap.ext
  intro X
  have h : ∀ Y, Q.P 0 (P.P 0 Y) = P.P 0 Y := by
    intro Y
    obtain ⟨Z,hz⟩ : P.P 0 Y ∈ LinearMap.range (Q.P 0) := by
      rw [Q.range_zero,← P.range_zero]
      exact LinearMap.mem_range_self _ _
    rw [← hz,Q.P_idem]
  have h' : P.P 0 (Q.P 0 X) = Q.P 0 X := by
    obtain ⟨Z,hz⟩ : Q.P 0 X ∈ LinearMap.range (P.P 0) := by
      rw [P.range_zero,← Q.range_zero]
      exact LinearMap.mem_range_self _ _
    rw [← hz,P.P_idem]
  have hp : Covariant A (P.P 0) := P.equivariant _
  exact h'.symm.trans ((hp.interchange (Q.equivariant 0) P X).trans (h X))

theorem reorder : ∃ e : Fin (P.k+1) ≃ Fin (Q.k+1), e 0 = 0 ∧ ∀ i, Q.P (e i) = P.P i := by
  choose f hf using match_exists P Q
  have hin : Function.Injective f := fun i j he =>
    unique P ((hf i).symm.trans ((congrArg Q.P he).trans (hf j)))
  have hsur : Function.Surjective f := by
    intro a
    obtain ⟨i,hi⟩ := match_exists Q P a
    exact ⟨i,unique Q ((hf i).trans hi)⟩
  exact ⟨Equiv.ofBijective f ⟨hin,hsur⟩,unique Q ((hf 0).trans (zero P Q).symm),hf⟩

end SectorOrder

theorem supersolutions {N d : ℕ} {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    (F : LaxData S ι) (h₅ : F.R5) :
    ∃ Cabs : ℝ, ∀ s, 1 ≤ s → ∀ Sec : LaxData.Sectors (F.aux s).T,
      ∃ m : Fin (Sec.k + 1) → ℝ, m 0 = 0 ∧ (∀ j, 0 ≤ m j) ∧
        (∀ j, j ≠ 0 → 1 + ∑ l, LaxData.pjl (F.R s 0) (Sec.P j) (Sec.P l) * m l ≤ m j) ∧
        ∀ j, m j ≤ Cabs * ((s:ℝ) + 1)^2 * Real.log (2+s) := by
  obtain ⟨_,C,h⟩ := h₅
  refine ⟨C,fun s hs P => ?_⟩
  obtain ⟨Q,_,m,h₀,hp,ht,hb⟩ := h s hs
  obtain ⟨e,he,heq⟩ := SectorOrder.reorder P Q
  refine ⟨fun j => m (e j),(congrArg m he).trans h₀,fun _ => hp _,?_,fun _ => hb _⟩
  intro j hj
  have ha := ht (e j) (he ▸ e.injective.ne hj)
  rw [← Equiv.sum_comp e] at ha
  simpa only [heq] using ha

end Kpz.ThermalCurrent
