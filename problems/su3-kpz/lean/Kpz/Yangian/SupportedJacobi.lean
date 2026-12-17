import Kpz.Yangian.SupportedRepeated

/-!
# Jacobi at the lowest root of degree two

For a degree-zero root z the bracket from the pair (z, k) to the
minimal root γ vanishes. Thus two of the three terms of Jacobi
determine one another, with no sum over the intermediate weight in
the second term.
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
namespace SymmetricSquare

variable {T : J → J → ℂ} {z : J}

variable {s : J}

lemma bracket_at (D : SimpleRoots R K) (h : R.rootWeight c = R.rootWeight a + R.rootWeight b) :
    adM (R.E a) (R.E b) = (R.N a b c:ℂ) • R.E c := by
  classical
  rw [R.raise,Finset.sum_eq_single c]
  · intro j _ hj
    have : R.N a b j = 0 := by
      by_contra hn
      exact hj (D.distinct ((RootBasis.weight_add hn).trans h.symm))
    rw [this,Complex.ofReal_zero,zero_smul]
  exact fun h => (h (mem_univ _)).elim

lemma neutral_outer (m : D.MinimalPair f γ) (hz : D.degree f z = 0)
    (hg : R.N s c γ ≠ 0) (hc : R.N z b c ≠ 0) :
    adM (R.E z) (adM (R.E s) (R.E b)) = 0 := by
  rw [R.raise,map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hn : R.N s b k = 0
  · rw [hn,Complex.ofReal_zero,zero_smul,map_zero]
  have he : R.rootWeight γ = R.rootWeight z + R.rootWeight k := by
    rw [RootBasis.weight_add hg,RootBasis.weight_add hc,RootBasis.weight_add hn]
    abel
  have hh : R.N z k γ = 0 := by
    by_contra h
    exact zero_ne_one (hz.symm.trans (m.split z k h).1)
  rw [map_smul,bracket_at D he,hh,Complex.ofReal_zero,zero_smul,smul_zero]

lemma neutral_jacobi (m : D.MinimalPair f γ) (hz : D.degree f z = 0)
    (hg : R.N s c γ ≠ 0) (hc : R.N z b c ≠ 0) :
    (∑ a, (R.N z s a:ℂ) * R.N a b γ) = -((R.N z b c:ℂ) * R.N s c γ) := by
  have he := neutral_outer m hz hg hc
  rw [ad_derivation,bracket_at D (RootBasis.weight_add hc),map_smul,
    bracket_at D (RootBasis.weight_add hg),smul_smul,add_eq_zero_iff_eq_neg] at he
  apply smul_left_injective ℂ (D.faithful γ)
  dsimp only
  rw [neg_smul,← he,ad_skew,R.raise,map_sum,← Finset.sum_neg_distrib,Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hn : R.N z s a = 0
  · rw [hn,Complex.ofReal_zero,zero_mul,zero_smul,zero_smul,map_zero,neg_zero]
  have ha : R.rootWeight γ = R.rootWeight a + R.rootWeight b := by
    rw [RootBasis.weight_add hg,RootBasis.weight_add hc,RootBasis.weight_add hn]
    abel
  rw [map_smul,ad_skew,bracket_at D ha,smul_neg,neg_neg,smul_smul]

end SymmetricSquare

end Kpz.Yangian.SimpleRoots

