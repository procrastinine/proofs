import Kpz.Yangian.DiagramEdge

/-!
# A multiple edge can only continue along a path

Start at the multiple edge with the orthogonal projection of one
of its roots away from the other. The squared norm of the projection
is at most half that of the endpoint. On following an edge add the
new simple root to this vector. The same norm estimate excludes
branching and any further multiple edge.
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

structure Tail (D : SimpleRoots R K) (p i : K) (u : I → ℝ) : Prop where
  positive : ∀ w, (∀ j, 0 < w ⬝ᵥ D.node j) → 0 < w ⬝ᵥ u
  bound : u ⬝ᵥ u ≤ D.sq i / 2
  head : u ⬝ᵥ D.node i ≤ D.sq i / 2
  prev : u ⬝ᵥ D.node p ≤ 0
  rest : ∀ j, j ≠ p → u ⬝ᵥ D.node j ≤ D.node i ⬝ᵥ D.node j

lemma start_tail {t : ℝ} (ht : 0 ≤ t)
    (h₁ : D.node i ⬝ᵥ D.node p + t * D.sq p = 0)
    (h₂ : D.sq i + t * (D.node i ⬝ᵥ D.node p) ≤ D.sq i / 2) :
    D.Tail p i (D.node i + t • D.node p) ∧
      (D.node i + t • D.node p) ⬝ᵥ (D.node i + t • D.node p) =
        D.sq i + t * (D.node i ⬝ᵥ D.node p) := by
  have he : (D.node i + t • D.node p) ⬝ᵥ (D.node i + t • D.node p) =
        D.sq i + t * (D.node i ⬝ᵥ D.node p) := by
    simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      dotProduct_comm (D.node p) (D.node i)]
    unfold sq at *
    linear_combination t * h₁
  refine ⟨⟨?_,he.trans_le h₂,?_,?_,?_⟩,he⟩
  · intro w hw
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (hw _) (mul_nonneg ht (hw _).le)
  · rw [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (D.node p)]
    exact h₂
  · rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    exact h₁.le
  intro j hj
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (D.node_obtuse (Ne.symm hj)))

theorem Multiple.start (h : D.Multiple p i) :
    (∃ u, D.Tail p i u ∧ (D.sq p = 3 * D.sq i → u ⬝ᵥ u ≤ D.sq i / 4)) ∧
    (∃ u, D.Tail i p u ∧ (D.sq p = 3 * D.sq i → u ⬝ᵥ u ≤ D.sq p / 4)) := by
  have he := h.2
  have hp := D.sq_pos i
  constructor
  · rw [dotProduct_comm] at he
    obtain ⟨hu,he'⟩ := start_tail (D:=D) (p:=p) (i:=i) (t:=1/2) (by norm_num)
      (by linarith) (by rcases h.1 with h|h <;> linarith)
    exact ⟨_,hu,fun _ => by linarith⟩
  rcases h.1 with h|h
  · obtain ⟨hu,he'⟩ := start_tail (D:=D) (p:=i) (i:=p) (t:=1) (by norm_num)
      (by linarith) (by linarith)
    exact ⟨_,hu,fun _ => by linarith⟩
  obtain ⟨hu,he'⟩ := start_tail (D:=D) (p:=i) (i:=p) (t:=3/2) (by norm_num)
    (by linarith) (by linarith)
  exact ⟨_,hu,fun _ => by linarith⟩

namespace Tail

lemma step_sq (h : D.Tail p i u) (fr : RootFrame R ρ)
    (j : K) (hj : j ≠ p) {t : ℝ} (ht : 0 ≤ t) :
    0 < u ⬝ᵥ u + 2*t*(D.node i ⬝ᵥ D.node j) + t^2 * D.sq j := by
  obtain ⟨w,hw⟩ := fr.chamber
  have hp : 0 < w ⬝ᵥ (u + t • D.node j) := by
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (h.positive _ fun _ => hw _) (mul_nonneg ht (hw _).le)
  have hh := chamber_sq hp
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (D.node j) u] at hh
  unfold sq
  linarith [mul_le_mul_of_nonneg_left (h.rest j hj) ht]

lemma thin (h : D.Tail p i u) (fr : RootFrame R ρ) (he : D.Edge i j) (hj : j ≠ p) :
    D.Thin i j := by
  rcases he.cases fr with e|e|e
  · exact e
  · have hh := h.step_sq fr j hj (t:=1) (by norm_num)
    rcases e.1 with he|he <;> linarith [h.bound,e.2,D.sq_pos j]
  have hh := h.step_sq fr j hj (t:=1/2) (by norm_num)
  rw [dotProduct_comm (D.node i) (D.node j)] at hh
  rcases e.1 with he|he <;> linarith [h.bound,e.2,D.sq_pos i]

lemma next (h : D.Tail p i u) (fr : RootFrame R ρ) (he : D.Edge i j) (hj : j ≠ p) :
    D.Tail i j (u + D.node j) := by
  obtain ⟨hl,hh⟩ := h.thin fr he hj
  have hu := h.rest j hj
  constructor
  · intro w hw
    rw [dotProduct_add]
    exact add_pos (h.positive w hw) (hw j)
  · rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (D.node j) u]
    change u ⬝ᵥ u + _ + (_ + D.sq j) ≤ _
    linarith [h.bound]
  · rw [add_dotProduct]
    change u ⬝ᵥ D.node j + D.sq j ≤ _
    linarith
  · rw [add_dotProduct,dotProduct_comm (D.node j)]
    linarith [h.head]
  intro k hk
  rw [add_dotProduct]
  refine add_le_of_nonpos_left ?_
  by_cases hp : k = p
  · subst k
    exact h.prev
  exact (h.rest k hp).trans (D.node_obtuse (Ne.symm hk))

lemma unique (h : D.Tail p i u) (fr : RootFrame R ρ)
    (he : D.Edge i j) (hj : j ≠ p) (he' : D.Edge i k) (hk : k ≠ p) : j = k := by
  by_contra hn
  obtain ⟨hl,hh⟩ := h.thin fr he hj
  obtain ⟨hl',hh'⟩ := h.thin fr he' hk
  obtain ⟨w,hw⟩ := fr.chamber
  have hp : 0 < w ⬝ᵥ (u + (1/2:ℝ) • (D.node j + D.node k)) := by
    rw [dotProduct_add,dotProduct_smul,dotProduct_add,smul_eq_mul]
    exact add_pos (h.positive w (fun _ => hw _)) (mul_pos (by norm_num) (add_pos (hw _) (hw _)))
  have ht := chamber_sq hp
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (D.node j) u,dotProduct_comm (D.node k) u,
    dotProduct_comm (D.node k) (D.node j)] at ht
  have hl₁ : D.node j ⬝ᵥ D.node j = D.sq i := hl.symm
  have hl₂ : D.node k ⬝ᵥ D.node k = D.sq i := hl'.symm
  linarith [h.bound,h.rest j hj,h.rest k hk,D.node_obtuse hn]

end Tail

end Kpz.Yangian.SimpleRoots

