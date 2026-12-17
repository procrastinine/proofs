import Kpz.Yangian.DiagramTail

/-!
# Extending one side of a multiple edge

A maximal simple path away from the edge has no neighbors outside
the path other than the node across the edge. Its successive roots
have equal lengths and the Gram matrix is tridiagonal.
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

structure Arm (D : SimpleRoots R K) (p i : K) (x : ℕ → K) (n : ℕ) : Prop where
  pos : 0 < n
  first : x 0 = i
  away : ∀ a, a < n → x a ≠ p
  inj : ∀ a b, a < n → b < n → x a = x b → a = b
  step : ∀ a, a+1 < n → D.Edge (x a) (x (a+1))
  start : ∃ u, D.Tail p i u

namespace Arm

def prev (p : K) (x : ℕ → K) (a : ℕ) : K :=
  if a = 0 then p else x (a-1)

lemma prev_ne (h : D.Arm p i x n) (ha : a₀+1 < n) :
    x (a₀+1) ≠ prev p x a₀ := by
  unfold prev
  split
  · exact h.away _ ha
  intro he
  have := h.inj _ _ ha (show a₀-1 < n by omega) he
  omega

lemma tails (h : D.Arm p i x n) (fr : RootFrame R ρ) (ha : a₀ < n) :
    ∃ u, D.Tail (prev p x a₀) (x a₀) u := by
  induction a₀ with
  | zero => simpa only [prev,↓reduceIte,h.first] using h.start
  | succ a ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    rw [show prev p x (a+1) = x a by simp [prev]]
    exact ⟨_,hu.next fr (h.step a ha) (h.prev_ne ha)⟩

lemma thin (h : D.Arm p i x n) (fr : RootFrame R ρ) (ha : a₀+1 < n) :
    D.Thin (x a₀) (x (a₀+1)) := by
  obtain ⟨u,hu⟩ := h.tails fr (a₀:=a₀) (by omega)
  exact hu.thin fr (h.step _ ha) (h.prev_ne ha)

lemma length (h : D.Arm p i x n) (fr : RootFrame R ρ) (ha : a₀ < n) :
    D.sq (x a₀) = D.sq i := by
  induction a₀ with
  | zero => rw [h.first]
  | succ a ih => exact (h.thin fr ha).1.symm.trans (ih (by omega))

lemma farther (h : D.Arm p i x n) (fr : RootFrame R ρ)
    (ha : a₀+1 < b₀) (hb : b₀ < n) : D.node (x a₀) ⬝ᵥ D.node (x b₀) = 0 := by
  obtain ⟨u,hu⟩ := h.tails fr (a₀:=a₀) (by omega)
  have hne : x a₀ ≠ x b₀ := fun e => (show a₀ ≠ b₀ by omega)
    (h.inj _ _ (by omega) hb e)
  refine le_antisymm (D.node_obtuse hne) (le_of_not_gt fun he => ?_)
  have hp : x b₀ ≠ prev p x a₀ := by
    unfold prev
    split
    · exact h.away _ hb
    exact fun e => (show b₀ ≠ a₀-1 by omega) (h.inj _ _ hb (by omega) e)
  have hx := hu.unique fr (h.step a₀ (by omega)) (h.prev_ne (by omega)) he hp
  have := h.inj _ _ (by omega) hb hx
  omega

lemma gram (h : D.Arm p i x n) (fr : RootFrame R ρ)
    (ha : a₀ < b₀) (hb : b₀ < n) :
    D.node (x a₀) ⬝ᵥ D.node (x b₀) = if b₀ = a₀+1 then -D.sq i / 2 else 0 := by
  split
  · subst b₀
    linarith [(h.thin fr hb).2,h.length fr (a₀:=a₀) (by omega)]
  exact h.farther fr (by omega) hb

lemma bound (h : D.Arm p i x n) : n ≤ Fintype.card K := by
  have hi : Function.Injective (fun a : Fin n => x a) :=
    fun a b e => Fin.ext (h.inj _ _ a.isLt b.isLt e)
  simpa using Fintype.card_le_of_injective _ hi

def Closed (D : SimpleRoots R K) (p : K) (x : ℕ → K) (n : ℕ) : Prop :=
  ∀ a, a < n → ∀ j, D.Edge (x a) j → j ≠ p → ∃ b, b < n ∧ x b = j

lemma extend (h : D.Arm p i x n) (fr : RootFrame R ρ)
    (ha : a₀ < n) (he : D.Edge (x a₀) j) (hj : j ≠ p)
    (ho : ∀ b, b < n → x b ≠ j) :
    ∃ y, D.Arm p i y (n+1) := by
  obtain ⟨u,hu⟩ := h.tails fr ha
  have hp : j ≠ prev p x a₀ := by
    unfold prev
    split
    · exact hj
    exact Ne.symm (ho _ (by omega))
  have hlast : a₀+1 = n := by
    by_contra hn
    have hb : a₀+1 < n := by omega
    exact ho _ hb (hu.unique fr (h.step a₀ hb) (h.prev_ne hb) he hp)
  let y := fun b => if b = n then j else x b
  have hy (b) (hb : b < n) : y b = x b := ite_eq_right hb.ne
  have ht : y n = j := ite_eq_left rfl
  refine ⟨y,Nat.succ_pos _,(hy 0 h.pos).trans h.first,?_,?_,?_,h.start⟩
  · intro a ha
    by_cases e : a = n
    · rwa [e,ht]
    rw [hy a (by omega)]
    exact h.away _ (by omega)
  · intro a b ha hb e
    by_cases ea : a = n
    · by_cases eb : b = n
      · exact ea.trans eb.symm
      rw [ea,ht,hy b (by omega)] at e
      exact (ho b (by omega) e.symm).elim
    by_cases eb : b = n
    · rw [eb,ht,hy a (by omega)] at e
      exact (ho a (by omega) e).elim
    rw [hy a (by omega),hy b (by omega)] at e
    exact h.inj _ _ (by omega) (by omega) e
  intro a ha
  rw [hy a (by omega)]
  by_cases ea : a = a₀
  · rw [ea,hlast,ht]
    exact he
  rw [hy _ (by omega)]
  exact h.step a (by omega)

theorem maximal (fr : RootFrame R ρ) (hp : i ≠ p) (hs : ∃ u, D.Tail p i u) :
    ∃ n x, D.Arm p i x n ∧ Closed D p x n := by
  classical
  let S := (Finset.range (Fintype.card K+1)).filter fun m => ∃ x, D.Arm p i x m
  have mem {m x} (h : D.Arm p i x m) : m ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.bound),x,h⟩
  have h : D.Arm p i (fun _ => i) 1 :=
    ⟨one_pos,rfl,fun _ _ => hp,fun _ _ _ _ _ => by omega,fun _ h => by omega,hs⟩
  obtain ⟨n,hn,hm⟩ := Finset.exists_max_image S id ⟨1,mem h⟩
  obtain ⟨x,hx⟩ := (mem_filter.mp hn).2
  refine ⟨n,x,hx,?_⟩
  intro a ha j he hj
  by_contra! ho
  obtain ⟨y,hy⟩ := hx.extend fr ha he hj ho
  exact (Nat.lt_succ_self n).not_ge (hm _ (mem hy))

end Arm

end Kpz.Yangian.SimpleRoots

