import Kpz.ThermalCurrent.VertexRayString

/-!
# Weyl reflection in a physical weight string

Moving first to the top and then to the reflected position gives both
the integral coroot pairing and a witness of the reflected weight.
This calculation uses only the root operators in the site matrices.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace StringWeight

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ}


lemma forward (ha : U.AdjointWeight E u) (hf : U.AdjointWeight F (-u))
    (hb : adM E F = U.linearH u) (hu : 0 < u ⬝ᵥ u)
    (hx : U.HasWeight X η) (hn : X ≠ 0) (hp : 0 ≤ u ⬝ᵥ η) :
    ∃ k : ℕ, 2 * (u ⬝ᵥ η) = (k:ℝ) * (u ⬝ᵥ u) ∧
      ∃ Y, Y ≠ 0 ∧ U.HasWeight Y (η - (k:ℝ) • u) := by
  obtain ⟨m,hm,hm'⟩ := last ha hx hn hu
  have hw := weight ha hx m
  obtain ⟨n,hₙ,ht⟩ := last hf hw hm (by rw [neg_dotProduct,dotProduct_neg,neg_neg];exact hu)
  rw [pow_succ',mul_assoc] at hm'
  have hl := length hf hw hb hm' hₙ ht
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at hl
  have hc : 2*m ≤ n := by
    have hk : 2*(m:ℝ) ≤ n :=
      le_of_mul_le_mul_right (by linarith) hu
    exact_mod_cast hk
  refine ⟨n - 2*m,?_,F^(n-m) * (E^m * X),?_,?_⟩
  · rw [Nat.cast_sub hc,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  · intro hz
    apply hₙ
    rw [show n = m + (n-m) by omega,pow_add,mul_assoc,hz,mul_zero]
  have he : η - ((n-2*m:ℕ):ℝ) • u =
      η + (m:ℝ) • u + ((n-m:ℕ):ℝ) • (-u) := by
    rw [Nat.cast_sub hc,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : m ≤ n)]
    module
  rw [he]
  exact weight hf hw _

theorem reflect [Nonempty J] (h : RootFrame U ρ) (i : J)
    (hx : U.HasWeight X η) (hn : X ≠ 0) :
    ∃ k : ℤ, 2 * (U.rootWeight i ⬝ᵥ η) = (k:ℝ) * (U.rootWeight i ⬝ᵥ U.rootWeight i) ∧
      ∃ Y, Y ≠ 0 ∧ U.HasWeight Y (η - (k:ℝ) • U.rootWeight i) := by
  have hu := square_positive U i
  rcases le_total 0 (U.rootWeight i ⬝ᵥ η) with hp | hp
  · obtain ⟨k,hk,Y,hy,hw⟩ := forward (U.adjoint_raise i) (U.adjoint_lower i)
      (h.coroot i) hu hx hn hp
    exact ⟨k,by simpa using hk,Y,hy,by simpa using hw⟩
  have hb : adM (U.F i) (U.E i) = U.linearH (-U.rootWeight i) := by
    rw [ad_skew,h.coroot]
    simp [RootBasis.linearH,Finset.sum_neg_distrib]
  have hs : 0 < (-U.rootWeight i) ⬝ᵥ (-U.rootWeight i) := by
    rw [neg_dotProduct,dotProduct_neg,neg_neg]
    exact hu
  obtain ⟨k,hk,Y,hy,hw⟩ := forward (U.adjoint_lower i) (by
    rw [neg_neg]; exact U.adjoint_raise i) hb hs hx hn (by
      rw [neg_dotProduct]; exact neg_nonneg.mpr hp)
  refine ⟨-(k:ℤ),?_,Y,hy,?_⟩
  · rw [neg_dotProduct,neg_dotProduct,dotProduct_neg,neg_neg] at hk
    push_cast
    linarith
  simpa only [Int.cast_neg,Int.cast_natCast,neg_smul,smul_neg] using hw

end StringWeight
end Kpz.ThermalCurrent
