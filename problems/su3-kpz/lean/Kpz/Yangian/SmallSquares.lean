import Kpz.Yangian.PairSelection

/-!
# The fundamental squares of G₂ and F₄

Order the G₂ summands by dimensions 1, 14, 27, 7 and the F₄
summands by dimensions 1, 52, 324, 273, 26. The Casimir of the
adjoint excludes a jump from index zero to index three. In F₄ the
absence of the 26 from the square of the 52 excludes the only
other jump compatible with swap parity.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace TensorSquare

variable {n : ℕ} (S : TensorSquare V (Fin n))

lemma parity_step (hs : ∀ j, S.ε j = (-1 : ℝ)^(j.val%2))
    {j k : Fin n} (he : S.graph.Adj j k) : j.val%2 ≠ k.val%2 := by
  intro hp
  have hh := S.edge_parity he
  rw [hs,hs,hp,← hs] at hh
  exact S.parity_ne_zero _ (by linarith)

lemma forbid_jump {j k a b : Fin n} (hab : ¬S.graph.Adj a b)
    (he : S.graph.Adj j k) : ¬(j.val = a.val ∧ k.val = b.val) := by
  rintro ⟨hj,hk⟩
  rw [Fin.ext hj,Fin.ext hk] at he
  exact hab he

def pathChart (f : ℕ → ℝ) (hf : ∀ l, l+1 < n → f (l+1) ≠ f l) :
    Coordinates (Fin n) Unit where
  pos j _ := j.val
  axis _ l := f l / 2
  base := -S.shift/2
  gap j _ l hl := by
    have hh := hf l (lt_of_le_of_lt hl j.isLt)
    exact fun h => hh (by linarith)

theorem path_matches (f : ℕ → ℝ) (hf : ∀ l, l+1 < n → f (l+1) ≠ f l)
    (hc : ∀ j, S.C j = f j.val)
    (hs : ∀ ⦃j k⦄, S.graph.Adj j k → j.val = k.val+1 ∨ k.val = j.val+1) :
    (S.pathChart f hf).Matches S.pair where
  spectral j := by
    simp only [pair,hc,Coordinates.value,pathChart,Fintype.sum_unique]
    ring
  step := by
    rw [S.pair_graph]
    intro j k he
    refine ⟨(),?_⟩
    rcases hs he with h | h
    · exact .inl ⟨h,fun a h' => (h' (Subsingleton.elim _ _)).elim⟩
    exact .inr ⟨h,fun a h' => (h' (Subsingleton.elim _ _)).elim⟩

end TensorSquare

namespace G2

def casimir : ℕ → ℝ
  | 0 => 0 | 1 => 8 | 2 => 28/3 | _ => 4

lemma gap (l : ℕ) (h : l+1 < 4) : casimir (l+1) ≠ casimir l := by
  have : l < 3 := by omega
  interval_cases l <;> norm_num [casimir]

structure Square (S : TensorSquare V (Fin 4)) : Prop where
  eigen : ∀ j, S.C j = casimir j.val
  parity : ∀ j, S.ε j = (-1 : ℝ)^(j.val%2)
  singlet : S.Singlet 0
  adjoint : G.Cadj = 8

variable {S : TensorSquare V (Fin 4)} (D : Square S)

include D

lemma step {j k : Fin 4} (he : S.graph.Adj j k) : j.val = k.val+1 ∨ k.val = j.val+1 := by
  have hh : ¬S.graph.Adj 3 0 := by
    intro h
    have hx := S.singlet_gap D.singlet h
    rw [D.eigen,D.eigen,D.adjoint] at hx
    norm_num [casimir] at hx
  have ha := S.forbid_jump hh he
  have hb := S.forbid_jump hh he.symm
  have hp := S.parity_step D.parity he
  norm_num at ha hb
  omega

theorem chart : (S.pathChart casimir gap).Matches S.pair :=
  S.path_matches casimir gap D.eigen (fun _ _ he => step D he)

end G2

namespace F4

def casimir : ℕ → ℝ
  | 0 => 0 | 1 => 18 | 2 => 26 | 3 => 24 | _ => 12

lemma gap (l : ℕ) (h : l+1 < 5) : casimir (l+1) ≠ casimir l := by
  have : l < 4 := by omega
  interval_cases l <;> norm_num [casimir]

structure Square (S : TensorSquare V (Fin 5)) where
  eigen : ∀ j, S.C j = casimir j.val
  parity : ∀ j, S.ε j = (-1 : ℝ)^(j.val%2)
  singlet : S.Singlet 0
  adjoint : G.Cadj = 18
  adjoint_sector : S.AdjointSector 1
  no_26 : S.AbsentFromAdjointSquare 4

variable {S : TensorSquare V (Fin 5)} (D : Square S)

include D

lemma step {j k : Fin 5} (he : S.graph.Adj j k) : j.val = k.val+1 ∨ k.val = j.val+1 := by
  have hh : ¬S.graph.Adj 3 0 := by
    intro h
    have hx := S.singlet_gap D.singlet h
    rw [D.eigen,D.eigen,D.adjoint] at hx
    norm_num [casimir] at hx
  have hf := S.no_adjoint_edge D.no_26 D.adjoint_sector
  have ha := S.forbid_jump hh he
  have hb := S.forbid_jump hh he.symm
  have hc := S.forbid_jump hf he
  have hd := S.forbid_jump hf he.symm
  have hp := S.parity_step D.parity he
  norm_num at ha hb hc hd
  omega

theorem chart : (S.pathChart casimir gap).Matches S.pair :=
  S.path_matches casimir gap D.eigen (fun _ _ he => step D he)

end F4

end Kpz.Yangian
