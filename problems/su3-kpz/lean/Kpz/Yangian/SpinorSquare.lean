import Kpz.Yangian.Clifford

/-!
# Rational phases on the odd orthogonal spinor square

The Clifford expansion identifies the summands with exterior degrees
up to r. Monomials of larger degree represent the complementary
degree. Ordering the even degrees upwards and the odd degrees
downwards turns each allowed edge into one step.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

abbrev CliffordIndex (r : ℕ) := Fin (2*r+1)

def foldedDegree (X : Finset (CliffordIndex r)) : Fin (r+1) :=
  ⟨min X.card (2*r+1-X.card),by omega⟩

/-- The map L vectorizes endomorphisms of the spinor space.
The matrices dual give the coefficient maps for the basis of
Clifford words of degree at most r. -/
structure SpinorSquare (S : TensorSquare V (Fin (r+1))) where
  C : Clifford (CliffordIndex r) d
  L : One d →ₗ[ℂ] Two d
  dual : Finset (CliffordIndex r) → Two d
  basis : ∀ j, S.P j = ∑ X ∈ (Finset.univ : Finset (CliffordIndex r)).powersetCard j.val,
    L (C.word X) * dual X
  degree : ∀ X, S.P (foldedDegree X) * L (C.word X) = L (C.word X)
  generator : ∀ a, ∃ p q z, p ≠ q ∧ ∀ X, diffSpin V a * L (C.word X) =
    (z : ℂ) • L (C.act p q X)
  casimir : ∀ j, S.C j = (j.val : ℝ) * (2*r+1-j.val)

namespace SpinorSquare

variable {S : TensorSquare V (Fin (r+1))} (D : SpinorSquare S)

include D

lemma degree_step {j k : Fin (r+1)} (he : S.graph.Adj j k) :
    j.val = k.val+2 ∨ k.val = j.val+2 ∨
    (j.val = r ∧ k.val+1 = r) ∨ (k.val = r ∧ j.val+1 = r) := by
  obtain ⟨a,ha⟩ := he
  have hh : ∃ X : Finset (CliffordIndex r), X.card = k.val ∧
      S.P j * (diffSpin V a * D.L (D.C.word X)) ≠ 0 := by
    by_contra! h
    apply ha
    rw [D.basis k,Finset.mul_sum]
    refine Finset.sum_eq_zero fun X hX => ?_
    rw [← mul_assoc,mul_assoc (S.P j),h X (Finset.mem_powersetCard.mp hX).2,zero_mul]
  obtain ⟨X,hX,hne⟩ := hh
  obtain ⟨p,q,z,hpq,hz⟩ := D.generator a
  rw [hz] at hne
  have hn : D.C.act p q X ≠ 0 := by
    intro he
    rw [he,map_zero,smul_zero,mul_zero] at hne
    contradiction
  obtain ⟨Y,hY,c,hc⟩ := D.C.degree_change hpq hn
  have hj : j = foldedDegree Y := by
    by_contra h
    rw [hc,map_smul,← D.degree Y,mul_smul_comm,mul_smul_comm,← mul_assoc,S.orth j _ h,
      zero_mul,smul_zero,smul_zero] at hne
    contradiction
  have hcard : Y.card ≤ 2*r+1 := by simpa [CliffordIndex] using Finset.card_le_univ Y
  rw [hj]
  dsimp [foldedDegree]
  omega

omit D

def position (r j : ℕ) := if j%2 = 0 then j/2 else r-j/2

def degreeAt (r l : ℕ) := if 2*l ≤ r then 2*l else 2*(r-l)+1

lemma inverse {j : ℕ} (h : j ≤ r) : degreeAt r (position r j) = j := by
  unfold degreeAt position
  split_ifs <;> omega

lemma degree_bound {l : ℕ} (h : l ≤ r) : degreeAt r l ≤ r := by
  unfold degreeAt
  split_ifs <;> omega

lemma degree_ne {l : ℕ} (h : l < r) : degreeAt r (l+1) ≠ degreeAt r l := by
  unfold degreeAt
  split_ifs <;> omega

def cost (r l : ℕ) : ℝ := (degreeAt r l : ℝ) * (2*r+1-degreeAt r l)/2

lemma cost_gap {l : ℕ} (h : l < r) : cost r (l+1) ≠ cost r l := by
  have hx : (degreeAt r (l+1) : ℝ) ≤ r := by exact_mod_cast degree_bound h
  have hy : (degreeAt r l : ℝ) ≤ r := by exact_mod_cast degree_bound h.le
  have hn : (degreeAt r (l+1) : ℝ) ≠ degreeAt r l := by exact_mod_cast degree_ne h
  have hg : (2*(r : ℝ)+1 - degreeAt r (l+1) - degreeAt r l) ≠ 0 := by linarith
  intro he
  unfold cost at he
  exact mul_ne_zero (sub_ne_zero.mpr hn) hg (by linarith)

def chart (S : TensorSquare V (Fin (r+1))) : Coordinates (Fin (r+1)) Unit where
  pos j _ := position r j.val
  axis _ := cost r
  base := -S.shift/2
  gap j _ l hl := by
    apply cost_gap
    unfold position at hl
    split_ifs at hl <;> omega

include D

theorem matches_spectrum : (chart S).Matches S.pair where
  spectral j := by
    simp only [TensorSquare.pair,D.casimir,Coordinates.value,chart,Fintype.sum_unique,cost,
      inverse (show j.val ≤ r by omega)]
    ring
  step := by
    rw [S.pair_graph]
    intro j k he
    have h := D.degree_step he
    refine ⟨(),?_⟩
    have h₁ : position r j.val = position r k.val + 1 ∨
        position r k.val = position r j.val + 1 := by
      unfold position
      split_ifs <;> omega
    rcases h₁ with hj | hk
    · exact .inl ⟨hj,fun l hl => (hl (Subsingleton.elim _ _)).elim⟩
    exact .inr ⟨hk,fun l hl => (hl (Subsingleton.elim _ _)).elim⟩

theorem phases (j : Fin (r+1)) : S.pair.Labels j ((chart S).labels j) :=
  D.matches_spectrum.phases j

end SpinorSquare

end Kpz.Yangian
