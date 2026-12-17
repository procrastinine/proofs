import Kpz.Yangian.SupportedJacobi

/-!
# A scalar identity at a supported simple root

Raise the vanishing symmetric splitting by the supported simple
root and its complement in γ. Jacobi reduces the intermediate sums
to real squares. Each correction comes from a degree-zero root.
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

def cost (D : SimpleRoots R K) (f : K → ℕ) (u : J → ℝ) (s c z b : J) : ℝ :=
  if D.degree f z = 0 then (u s - u c + 2 * u z) * (R.N z b c)^2 else 0

lemma cost_one (m : D.MinimalPair f γ) (hg : R.N s c γ ≠ 0)
    {u : J → ℝ} (hu : R.Weight u) (z b : J) :
    (∑ a, splitting R γ u a b * ((R.N z s a:ℂ) * R.N z b c)) =
      (- (R.N s c γ:ℂ)) * (cost D f u s c z b:ℂ) := by
  by_cases hc : R.N z b c = 0
  · simp [hc,cost]
  by_cases hz : D.degree f z = 0
  · have he := hu z b c hc
    calc
      _ = ((u s:ℂ) - u c + 2 * u z) * (∑ a, (R.N z s a:ℂ) * R.N a b γ) * R.N z b c := by
        rw [Finset.mul_sum,Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : R.N z s a = 0
        · simp [h]
        rw [splitting,hu z s a h,he,Complex.ofReal_add,Complex.ofReal_add]
        ring
      _ = _ := by
        rw [neutral_jacobi m hz hg hc,cost,ite_eq_left hz]
        push_cast
        ring
  rw [cost,ite_eq_right hz,Complex.ofReal_zero,mul_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : R.N z s a = 0
  · simp [h]
  have hn : R.N a b γ = 0 := by
    by_contra h'
    have := (m.split a b h').1
    have := (m.split s c hg).1
    have := D.degree_add f h
    omega
  simp [splitting,hn]

lemma cost_sum (m : D.MinimalPair f γ) (hg : R.N s c γ ≠ 0)
    {u : J → ℝ} (hu : R.Weight u) :
    (∑ a, ∑ b, splitting R γ u a b * ∑ z, (R.N z s a:ℂ) * R.N z b c) =
      (- (R.N s c γ:ℂ)) * ((∑ z, ∑ b, cost D f u s c z b:ℝ):ℂ) := by
  simp only [Complex.ofReal_sum,Finset.mul_sum]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => cost_one m hg hu z b

lemma balance (m : D.MinimalPair f γ) (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (hc : R.Commuting) (hi : 0 < f i)
    (hg : R.N (D.α i) c γ ≠ 0) (u : I → ℝ) :
    (R.values u (D.α i) - R.values u c) *
      (2 * D.pairing f (D.α i) - R.values (R.rootWeight (D.α i)) c) +
      (∑ z, ∑ b, cost D f (R.values u) (D.α i) c z b) = 0 := by
  classical
  obtain ⟨hs,hc'⟩ := m.split _ _ hg
  have he := row_balance (splitting_supported m (R.values u)) H fr
    (split_zero m H fr hc hi u) hs hc'
  rw [cost_sum m hg (R.values_add u),splitting] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  refine (mul_eq_zero.mp (show (R.N (D.α i) c γ:ℂ) * _ = 0 from ?_)).resolve_left
    (Complex.ofReal_ne_zero.mpr hg)
  linear_combination he

end SymmetricSquare

end Kpz.Yangian.SimpleRoots

