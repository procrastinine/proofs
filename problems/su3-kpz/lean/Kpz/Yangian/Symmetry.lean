import Kpz.Yangian.Rigidity
import Kpz.LaxFamily.WedgeAux

/-!
# Exchange of the two sites

Flipping the two sites preserves the local double-commutator equation.
Uniqueness and the involution property imply that the interaction itself is
invariant under exchange. This produces the swap symmetry used in the
Lax-family formulation directly from the two-site test.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

/-- Simultaneous exchange of the two factors in the row and column indices. -/
def flip : Two d ≃ₐ[ℂ] Two d := reindexAlgEquiv ℂ ℂ (Equiv.prodComm (Fin d) (Fin d))

lemma flip_swap (h : Two d) : flip h = swapM * h * swapM := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [mul_swapM_apply, swapM_mul_apply]
  rfl

lemma flip_kron (A B : One d) : flip (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [flip_swap, mul_swapM_apply, swapM_mul_apply, kronecker_apply, kronecker_apply, mul_comm]

lemma flip_ad (A B : Two d) : flip (adM A B) = adM (flip A) (flip B) := by
  rw [ad_apply, ad_apply, map_sub, map_mul, map_mul]

lemma flip_coupling (V : Rep G (Fin d)) : flip (coupling V) = coupling V := by
  simp only [coupling, map_sum, flip_kron]

variable {h : Two d} {σ : ℝ}

lemma Invariant.flipped (hi : Invariant V h) : Invariant V (flip h) := by
  intro a
  have hh := congrArg (flip (d := d)) (hi a)
  rw [map_mul, map_add, flip_kron, flip_kron, add_comm] at hh
  rw [map_mul, map_add, flip_kron, flip_kron, add_comm (1 ⊗ₖ V.T a)] at hh
  exact hh

lemma Test.flipped {v : Fin N → ℝ} (ht : Test V h σ (V.act v)) :
    Test V (flip h) σ (V.act v) := by
  have hz := ad_eq_zero ((coupling_invariant V).act v)
  rw [map_add, add_comm] at hz
  unfold Test at *
  have he := congrArg (flip (d := d)) ht
  rw [flip_ad, flip_ad, flip_coupling, flip_kron, map_smul, map_sub, flip_kron, flip_kron,
    eq_neg_of_add_eq_zero_left hz, map_neg, ← neg_sub, smul_neg, neg_inj] at he
  exact he

/-- No swap hypothesis is necessary in the local test. -/
theorem Test.swap (hi : Invariant V h) {v : Fin N → ℝ} (hv : v ≠ 0)
    (hσ : σ ≠ 0) (ht : Test V h σ (V.act v)) : swapM * h * swapM = h := by
  obtain ⟨c, hc⟩ := ht.flipped.unique hi.flipped hi hv hv hσ ht
  have his : flip (flip h) = h := by
    rw [flip_swap, flip_swap, ← mul_assoc, ← mul_assoc, swapM_mul_swapM, one_mul,
      mul_assoc, swapM_mul_swapM, mul_one]
  have he := congrArg (flip (d := d)) hc
  rw [map_sub, his, map_smul, map_one, ← hc] at he
  rw [← flip_swap, ← sub_eq_zero]
  have hh : (2 : ℂ) • (flip h - h) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (by rw [neg_sub]; exact he.symm)
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

/-- A nonzero test value on a nonzero spin excludes scalar interactions. -/
theorem Test.nonscalar {q : One d} (hq : q ≠ 0) (hqtr : trace q = 0)
    (hσ : σ ≠ 0) (ht : Test V h σ q) (z : ℂ) : h ≠ z • 1 := by
  intro he
  have hn : Nonempty (Fin d) := by
    by_contra! h0
    apply hq
    ext i
    exact isEmptyElim i
  unfold Test at ht
  rw [he, ad_apply, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self] at ht
  have hz := (smul_eq_zero.mp ht.symm).resolve_left (show (σ : ℂ) ≠ 0 by exact_mod_cast hσ)
  have hh := congrArg trR (sub_eq_zero.mp hz)
  rw [trR_kron_one, trR_kron, ntr_eq_zero_of_trace _ hqtr, zero_smul] at hh
  exact hq hh

/-- Construct the standard microscopic setting from the original hypotheses. -/
def Test.setting (hd : 2 ≤ d) (hh : hᴴ = h) (hi : Invariant V h)
    {v : Fin N → ℝ} (hv : v ≠ 0) (hσ : σ ≠ 0) (ht : Test V h σ (V.act v)) :
    Kpz.LaxFamily.Setting N d where
  𝔤 := G
  V := V
  two_le := hd
  h := h
  h_herm := hh
  h_inv := hi
  h_swap := ht.swap hi hv hσ
  h_ne := ht.nonscalar (V.act_ne_zero (V.cT_pos ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)) v hv)
    (V.trace_act v) hσ

end Kpz.Yangian
