import Kpz.Yangian.DiagramJoin

/-!
# Orthogonal coordinates along a classical path

Place the isolated node of a double edge first. Its root, multiplied
by r, gives the first axis. Adding each successive simple root gives
the next axis. The axes are orthogonal of squared norm r, which is
one in type B and one half in type C.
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

structure ClassicalPath (D : SimpleRoots R K) (p : K) (x : ℕ → K) (n : ℕ) (r : ℝ) : Prop where
  npos : 0 < n
  pos : 0 < r
  origin : r * D.sq p = 1
  norm : ∀ i, i < n → D.sq (x i) = 2 * r
  center : ∀ i, i < n → D.node p ⬝ᵥ D.node (x i) = if i = 0 then -1 else 0
  gram : ∀ i j, i < j → j < n →
    D.node (x i) ⬝ᵥ D.node (x j) = if j = i+1 then -r else 0
  cover : ∀ k, k = p ∨ ∃ i, i < n ∧ x i = k

theorem Arms.odd (h : D.Arms p q x y n 1) (fr : RootFrame R ρ)
    (hp : D.sq p = 2) (hq : D.sq q = 1) : D.ClassicalPath q x n 1 := by
  refine ⟨h.left.pos,one_pos,by rw [hq,one_mul],fun i hi => by rw [h.left.length fr hi,hp,mul_one],
    ?_,?_,?_⟩
  · intro i hi
    rw [dotProduct_comm]
    split
    · subst i
      rw [h.left.first]
      linarith [h.edge.2]
    have ht := h.cross i 0 hi one_pos (Or.inl ‹i ≠ 0›)
    rwa [h.right.first] at ht
  · intro i j hij hj
    rw [h.left.gram fr hij hj,hp]
    split <;> norm_num
  intro k
  rcases h.surj k with hx|⟨b,hb,rfl⟩
  · exact Or.inr hx
  exact Or.inl (by rw [show b = 0 by omega,h.right.first])

theorem Arms.symplectic (h : D.Arms p q x y 1 m) (fr : RootFrame R ρ)
    (hp : D.sq p = 2) (hq : D.sq q = 1) : D.ClassicalPath p y m (1/2) := by
  refine ⟨h.right.pos,by norm_num,by rw [hp];norm_num,
    fun i hi => by rw [h.right.length fr hi,hq];norm_num,?_,?_,?_⟩
  · intro i hi
    split
    · subst i
      rw [h.right.first]
      linarith [h.edge.2]
    have ht := h.cross 0 i one_pos hi (Or.inr ‹i ≠ 0›)
    rwa [h.left.first] at ht
  · intro i j hij hj
    rw [h.right.gram fr hij hj,hq]
    split <;> norm_num
  intro k
  rcases h.surj k with ⟨a,ha,rfl⟩|hy
  · exact Or.inl (by rw [show a = 0 by omega,h.left.first])
  exact Or.inr hy

lemma HighestWeight.simple_eval (H : D.HighestWeight f v) (i : K) :
    D.node i ⬝ᵥ H.ν = (f i:ℝ) * (D.sq i / 2) := by
  rw [dotProduct_comm]
  exact (H.coefficients (D.α i)).trans (D.simple_value _ _)

namespace ClassicalPath

variable {r : ℝ}

def axis (D : SimpleRoots R K) (p : K) (x : ℕ → K) (r : ℝ) : ℕ → I → ℝ
  | 0 => r • D.node p
  | i+1 => axis D p x r i + D.node (x i)

variable (P : D.ClassicalPath p x n r)

lemma symmetric (P : D.ClassicalPath p x n r) (ha : a₀ < n) (hb : b₀ < n) :
    D.node (x a₀) ⬝ᵥ D.node (x b₀) =
      if a₀ = b₀ then 2*r else if b₀ = a₀+1 ∨ a₀ = b₀+1 then -r else 0 := by
  rcases lt_trichotomy a₀ b₀ with h|h|h
  · rw [P.gram _ _ h hb]
    split_ifs <;> first | rfl | omega
  · subst b₀
    rw [ite_eq_left rfl]
    exact P.norm _ ha
  rw [dotProduct_comm,P.gram _ _ h ha]
  split_ifs <;> first | rfl | omega

include P

lemma axis_center (a : ℕ) (ha : a ≤ n) :
    axis D p x r a ⬝ᵥ D.node p = if a = 0 then 1 else 0 := by
  induction a with
  | zero =>
    rw [axis,smul_dotProduct,smul_eq_mul,ite_eq_left rfl]
    exact P.origin
  | succ a ih =>
    rw [axis,add_dotProduct,ih (by omega),dotProduct_comm (D.node (x a)),P.center _ ha]
    split_ifs <;> norm_num <;> omega

lemma axis_arm (a b : ℕ) (ha : a ≤ n) (hb : b < n) :
    axis D p x r a ⬝ᵥ D.node (x b) =
      if b = a then -r else if b+1 = a then r else 0 := by
  induction a with
  | zero =>
    rw [axis,smul_dotProduct,smul_eq_mul,P.center _ hb]
    split_ifs <;> first | contradiction | omega | ring
  | succ a ih =>
    rw [axis,add_dotProduct,ih (by omega),P.symmetric ha hb]
    split_ifs <;> first | omega | ring

lemma orthogonal (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    axis D p x r a ⬝ᵥ axis D p x r b = if a = b then r else 0 := by
  induction b with
  | zero =>
    rw [show axis D p x r 0 = r • D.node p from rfl,dotProduct_smul,smul_eq_mul,P.axis_center _ ha]
    split_ifs <;> ring
  | succ b ih =>
    rw [show axis D p x r (b+1) = axis D p x r b + D.node (x b) from rfl,dotProduct_add,ih (by omega),P.axis_arm _ _ ha hb]
    split_ifs <;> first | omega | ring

lemma positive_axis {w : I → ℝ} (hw : ∀ j, 0 < w ⬝ᵥ R.rootWeight j) (a : ℕ) :
    0 < w ⬝ᵥ axis D p x r a := by
  induction a with
  | zero =>
    rw [axis,dotProduct_smul,smul_eq_mul]
    exact mul_pos P.pos (hw _)
  | succ a ih =>
    rw [axis,dotProduct_add]
    exact add_pos ih (hw _)

end ClassicalPath

end Kpz.Yangian.SimpleRoots

