import Kpz.Yangian.NumberedLengths

/-!
# Identifying the excluded short node

A double edge with two nodes of each length occurs only in F₄.
In Bourbaki order the short node of that edge is number three.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent
open Kpz.ThermalRegister.Casimir
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {ρ : I → ℝ} {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {T : Dynkin} {D : DiagramData R T} {f : Fin T.rank → ℕ}


namespace Dynkin

lemma inner_number {i p j k : ℕ} (hc : T.cartan i p = -2)
    (hi : T.squareLength i = 1) (hj : T.squareLength j = 1)
    (hp : T.squareLength p = 2) (hk : T.squareLength k = 2)
    (hij : i ≠ j) (hpk : p ≠ k) : T = .F4 ∧ i = 3 := by
  cases T <;> simp only [cartan,squareLength] at * <;>
    split_ifs at * <;> norm_num at *
  all_goals omega

end Dynkin

namespace DiagramData

theorem inner_number (fr : RootFrame R ρ) {i : Fin T.rank}
    (h : D.InnerShortF4 i) : T = .F4 ∧ i.val + 1 = 3 := by
  obtain ⟨p,w,y,h,hp,hi⟩ := h
  have he := h.edge.2
  have hc := D.gram i p
  rw [dotProduct_comm,hp] at he
  rw [hi,one_mul] at hc
  have hu : T.cartan (i.val+1) (p.val+1) = -2 := by
    exact_mod_cast hc.symm.trans he
  have hw : D.sq (w 1) = 2 := (h.left.length fr (by decide : 1 < 2)).trans hp
  have hy : D.sq (y 1) = 1 := (h.right.length fr (by decide : 1 < 2)).trans hi
  rw [D.lengths fr] at hp hi hw hy
  refine Dynkin.inner_number hu hi hy hp hw ?_ ?_
  · intro hh
    have hm := h.right.inj 0 1 (by decide) (by decide)
      (h.right.first.trans (Fin.ext (by omega)))
    omega
  intro hh
  have hm := h.left.inj 0 1 (by decide) (by decide)
    (h.left.first.trans (Fin.ext (by omega)))
  omega

local instance : NeZero Dynkin.F4.rank := ⟨by decide⟩

lemma f4_inner {D : DiagramData R .F4} (fr : RootFrame R ρ) :
    D.InnerShortF4 2 := by
  have hp : D.sq 1 = 2 := (D.lengths fr 1).trans (by rfl)
  have hq : D.sq 2 = 1 := (D.lengths fr 2).trans (by rfl)
  have he : D.Multiple 1 2 := by
    refine ⟨Or.inl (by rw [hp,hq]; norm_num),?_⟩
    rw [D.gram]
    change D.sq 1 * ((-1:ℤ) : ℝ) = -(D.sq 1)
    simp
  obtain ⟨l,m,x,y,h⟩ := he.arms fr
  have hc : l = 2 ∧ m = 2 := by
    rcases h.double fr (by rw [hp,hq]; norm_num) with hm|hl|hs
    · have hr : D.sq 3 = 1 := (D.lengths fr 3).trans (by rfl)
      rcases h.surj 3 with ⟨a,ha,e⟩|⟨a,ha,e⟩
      · rw [← e,h.left.length fr ha,hp] at hr
        norm_num at hr
      rw [show a = 0 by omega,h.right.first] at e
      exact (show (2:Fin 4) ≠ 3 by decide) e |>.elim
    · have hr : D.sq 0 = 2 := (D.lengths fr 0).trans (by rfl)
      rcases h.surj 0 with ⟨a,ha,e⟩|⟨a,ha,e⟩
      · rw [show a = 0 by omega,h.left.first] at e
        exact (show (1:Fin 4) ≠ 0 by decide) e |>.elim
      rw [← e,h.right.length fr ha,hq] at hr
      norm_num at hr
    exact hs
  rw [hc.1,hc.2] at h
  exact ⟨1,x,y,h,hp,hq⟩

theorem inner_iff (D : DiagramData R T) (fr : RootFrame R ρ) (i : Fin T.rank) :
    D.InnerShortF4 i ↔ T = .F4 ∧ i.val + 1 = 3 := by
  refine ⟨inner_number fr,?_⟩
  rintro ⟨rfl,hi⟩
  have he : i = 2 := Fin.ext (show i.val = 2 by omega)
  rw [he]
  exact f4_inner fr

end DiagramData
end Kpz.Yangian
