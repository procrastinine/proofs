import Kpz.Yangian.DiagramArm

/-!
# Two paths exhaust the simple roots

Starting on either side of a multiple edge gives maximal paths
of different root lengths. Each is closed under neighbors except
across the initial edge, so connectedness exhausts the diagram.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

variable {p q k l : K} {u w : I → ℝ}

variable {x y : ℕ → K} {m n a₀ b₀ : ℕ}

structure Arms (D : SimpleRoots R K) (p q : K) (x y : ℕ → K) (n m : ℕ) : Prop where
  edge : D.Multiple p q
  left : D.Arm q p x n
  right : D.Arm p q y m
  surj : ∀ i, (∃ a, a < n ∧ x a = i) ∨ (∃ b, b < m ∧ y b = i)
  cross : ∀ a b, a < n → b < m → (a ≠ 0 ∨ b ≠ 0) → D.node (x a) ⬝ᵥ D.node (y b) = 0

lemma Arm.limit (h : D.Arm p i x n) (fr : RootFrame R ρ)
    (hu : D.Tail p i u) (hb : u ⬝ᵥ u ≤ D.sq i / 4) : n = 1 := by
  have := h.pos
  by_contra hn
  have ha : 0+1 < n := by omega
  have he := h.thin fr ha
  rw [h.first] at he
  have hp := hu.step_sq fr _ (h.away _ ha) (t:=1/2) (by norm_num)
  linarith [he.1,he.2]

theorem Multiple.arms (h : D.Multiple p q) (fr : RootFrame R ρ) :
    ∃ n m x y, D.Arms p q x y n m := by
  classical
  obtain ⟨⟨u,hu,_⟩,⟨v,hv,_⟩⟩ := h.start
  obtain ⟨n,x,hx,hl⟩ := Arm.maximal fr h.edge.ne ⟨v,hv⟩
  obtain ⟨m,y,hy,hr⟩ := Arm.maximal fr h.edge.symm.ne ⟨u,hu⟩
  refine ⟨n,m,x,y,h,hx,hy,?_,?_⟩
  · let S := Finset.univ.filter fun j =>
      (∃ a, a < n ∧ x a = j) ∨ (∃ b, b < m ∧ y b = j)
    have hs : ∀ j, j ∈ S ↔ (∃ a, a < n ∧ x a = j) ∨ (∃ b, b < m ∧ y b = j) := by
      intro j
      simp [S]
    have hp : p ∈ S := (hs p).mpr (Or.inl ⟨0,hx.pos,hx.first⟩)
    have hq : q ∈ S := (hs q).mpr (Or.inr ⟨0,hy.pos,hy.first⟩)
    have he : S = Finset.univ := by
      by_contra hn
      obtain ⟨i,hi,j,hj,he⟩ := D.connected S ⟨p,hp⟩ hn
      apply hj
      apply (hs j).mpr
      rcases (hs i).mp hi with ⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩
      · exact Or.inl (hl a ha j he (fun e => hj (e.symm ▸ hq)))
      exact Or.inr (hr b hb j he (fun e => hj (e.symm ▸ hp)))
    exact fun i => (hs i).mp (he.symm ▸ mem_univ i)
  intro a b ha hb hn
  have hne (a b) (ha : a < n) (hb : b < m) : x a ≠ y b := by
    intro e
    have hh := hx.length fr ha
    rw [e,hy.length fr hb] at hh
    exact h.lt.ne hh
  refine le_antisymm (D.node_obtuse (hne _ _ ha hb)) (le_of_not_gt fun he => ?_)
  rcases hn with ha'|hb'
  · have he' : D.Edge (y b) (x a) := Edge.symm he
    have hi : x a ≠ p := fun e => ha' (hx.inj _ _ ha hx.pos (e.trans hx.first.symm))
    obtain ⟨j,hj,hjx⟩ := hr b hb _ he' hi
    exact hne _ _ ha hj hjx.symm
  have hi : y b ≠ q := fun e => hb' (hy.inj _ _ hb hy.pos (e.trans hy.first.symm))
  obtain ⟨j,hj,hjx⟩ := hl a ha _ he hi
  exact hne _ _ hj hb hjx

lemma Arms.triple (h : D.Arms p q x y n m) (fr : RootFrame R ρ)
    (he : D.sq p = 3 * D.sq q) : n = 1 ∧ m = 1 := by
  obtain ⟨⟨u,hu,h₁⟩,⟨v,hv,h₂⟩⟩ := h.edge.start
  exact ⟨h.left.limit fr hv (h₂ he),h.right.limit fr hu (h₁ he)⟩

end Kpz.Yangian.SimpleRoots

