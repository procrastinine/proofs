import Kpz.Yangian.DiagramJoin

/-!
# The four diagrams admitting short simple roots

If both sides of a double edge extend, neither side can contain
three simple roots. Indeed the first three roots on one side and
the first two on the other give a positive combination of norm
zero. Thus the two end cases have type B or C, the double edge
with two roots on each side has type F, and the isolated triple
edge has type G.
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

namespace Arm

def three (D : SimpleRoots R K) (x : ℕ → K) : I → ℝ :=
  (3:ℝ) • D.node (x 0) + (2:ℝ) • D.node (x 1) + D.node (x 2)

def two (D : SimpleRoots R K) (x : ℕ → K) : I → ℝ :=
  (2:ℝ) • D.node (x 0) + D.node (x 1)

lemma three_sq (h : D.Arm q p x n) (fr : RootFrame R ρ) (hn : 3 ≤ n) :
    three D x ⬝ᵥ three D x = 6 * D.sq p := by
  have hs (a) (ha : a < n) : D.node (x a) ⬝ᵥ D.node (x a) = D.sq p := h.length fr ha
  have h₁ : D.node (x 0) ⬝ᵥ D.node (x 1) = -D.sq p / 2 :=
    (h.gram fr (a₀:=0) (b₀:=1) (by omega) (by omega)).trans (ite_eq_left rfl)
  have h₂ : D.node (x 1) ⬝ᵥ D.node (x 2) = -D.sq p / 2 :=
    (h.gram fr (a₀:=1) (b₀:=2) (by omega) (by omega)).trans (ite_eq_left rfl)
  have h₃ : D.node (x 0) ⬝ᵥ D.node (x 2) = 0 := h.farther fr (by omega) (by omega)
  simp only [three,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (D.node (x 1)) (D.node (x 0)),
    dotProduct_comm (D.node (x 2)) (D.node (x 0)),
    dotProduct_comm (D.node (x 2)) (D.node (x 1)),
    hs 0 (by omega),hs 1 (by omega),hs 2 (by omega),h₁,h₂,h₃]
  ring

lemma two_sq (h : D.Arm q p x n) (fr : RootFrame R ρ) (hn : 2 ≤ n) :
    two D x ⬝ᵥ two D x = 3 * D.sq p := by
  have hs (a) (ha : a < n) : D.node (x a) ⬝ᵥ D.node (x a) = D.sq p := h.length fr ha
  have h₁ : D.node (x 0) ⬝ᵥ D.node (x 1) = -D.sq p / 2 :=
    (h.gram fr (a₀:=0) (b₀:=1) (by omega) (by omega)).trans (ite_eq_left rfl)
  simp only [two,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (D.node (x 1)) (D.node (x 0)),hs 0 (by omega),hs 1 (by omega),h₁]
  ring

lemma length_test (h : D.Arm q p x n) (g : D.Arm p q y m) (fr : RootFrame R ρ)
    (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hc : ∀ a b, a < n → b < m → (a ≠ 0 ∨ b ≠ 0) → D.node (x a) ⬝ᵥ D.node (y b) = 0)
    {t : ℝ} (ht : 0 < t) :
    0 < 6 * D.sq p + 12 * t * (D.node p ⬝ᵥ D.node q) + 3 * t^2 * D.sq q := by
  have hxy : three D x ⬝ᵥ two D y = 6 * (D.node p ⬝ᵥ D.node q) := by
    simp only [three,two,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      hc 0 1 (by omega) (by omega) (by omega),hc 1 0 (by omega) (by omega) (by omega),
      hc 1 1 (by omega) (by omega) (by omega),hc 2 0 (by omega) (by omega) (by omega),
      hc 2 1 (by omega) (by omega) (by omega)]
    rw [h.first,g.first]
    ring
  obtain ⟨w,hw⟩ := fr.chamber
  have hw' (i) : 0 < w ⬝ᵥ D.node i := hw _
  have hp : 0 < w ⬝ᵥ (three D x + t • two D y) := by
    simp only [three,two,dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact add_pos (add_pos (add_pos (mul_pos (by norm_num) (hw' _))
      (mul_pos two_pos (hw' _))) (hw' _)) (mul_pos ht (add_pos (mul_pos two_pos (hw' _)) (hw' _)))
  have he := chamber_sq hp
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (two D y) (three D x),hxy,h.three_sq fr hn,g.two_sq fr hm] at he
  linarith

end Arm

theorem Arms.double (h : D.Arms p q x y n m) (fr : RootFrame R ρ)
    (he : D.sq p = 2 * D.sq q) : m = 1 ∨ n = 1 ∨ n = 2 ∧ m = 2 := by
  have h₁ := h.left.pos
  have h₂ := h.right.pos
  by_cases hm : m ≤ 1
  · exact Or.inl (by omega)
  by_cases hn : n ≤ 1
  · exact Or.inr (Or.inl (by omega))
  have ht := h.edge.2
  by_cases h₃ : 3 ≤ n
  · have hh := h.left.length_test h.right fr h₃ (by omega) h.cross (t:=2) (by norm_num)
    linarith
  by_cases h₄ : 3 ≤ m
  · have hh := h.right.length_test h.left fr h₄ (by omega) (fun a b ha hb h' =>
      (dotProduct_comm _ _).trans (h.cross b a hb ha h'.symm)) (t:=1) (by norm_num)
    rw [dotProduct_comm (D.node q) (D.node p)] at hh
    linarith
  exact Or.inr (Or.inr ⟨by omega,by omega⟩)

theorem short_shapes (D : SimpleRoots R K) (fr : RootFrame R ρ)
    (hi : D.sq i < 2) :
    ∃ p q n m x y, D.Arms p q x y n m ∧ D.sq p = 2 ∧ (∃ b, b < m ∧ y b = i) ∧
      ((D.sq q = 1 ∧ (m = 1 ∨ n = 1 ∨ n = 2 ∧ m = 2)) ∨
       (D.sq q = 2/3 ∧ n = 1 ∧ m = 1)) := by
  obtain ⟨p,q,hp,he⟩ := D.multiple_of_short fr hi
  obtain ⟨n,m,x,y,h⟩ := he.arms fr
  refine ⟨p,q,n,m,x,y,h,hp,?_,?_⟩
  · rcases h.surj i with ⟨a,ha,rfl⟩|hy
    · linarith [h.left.length fr ha]
    exact hy
  rcases he.1 with h₂|h₃
  · exact Or.inl ⟨by linarith,h.double fr h₂⟩
  exact Or.inr ⟨by linarith,h.triple fr h₃⟩

end Kpz.Yangian.SimpleRoots

