import Kpz.ThermalCurrent.VertexRootHalf

/-!
# Finite root strings in the single-site representation

Starting at a nonzero weight matrix, repeated application of a root
operator must terminate because the corresponding real eigenvalue
increases by a fixed positive amount. The lowering formula then fixes
the length of the string through a highest matrix.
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


lemma step (ha : U.AdjointWeight E u) (hx : U.HasWeight X η) :
    U.HasWeight (E * X) (η + u) := by
  intro a
  have h := ha a
  rw [ad_apply,sub_eq_iff_eq_add] at h
  rw [← mul_assoc,h,add_mul,smul_mul_assoc,mul_assoc,hx,mul_smul_comm,
    Pi.add_apply,Complex.ofReal_add,add_smul,add_comm]

lemma weight (ha : U.AdjointWeight E u) (hx : U.HasWeight X η) (k : ℕ) :
    U.HasWeight (E^k * X) (η + (k:ℝ) • u) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    simpa only [pow_succ',mul_assoc,Nat.cast_succ,add_smul,one_smul,add_assoc] using step ha ih

lemma last (ha : U.AdjointWeight E u) (hx : U.HasWeight X η)
    (hn : X ≠ 0) (hu : 0 < u ⬝ᵥ u) :
    ∃ k : ℕ, E^k * X ≠ 0 ∧ E^(k+1) * X = 0 := by
  have hz : ∃ k : ℕ, E^k * X = 0 := by
    obtain ⟨k,hk⟩ := exists_nat_gt ((‖U.linearH u‖ - u ⬝ᵥ η)/(u ⬝ᵥ u))
    refine ⟨k,?_⟩
    by_contra h
    have ht : U.linearH u * (E^k * X) = ((u ⬝ᵥ (η + (k:ℝ) • u):ℝ):ℂ) • (E^k * X) :=
      (weight ha hx k).linear u
    have he := norm_mul_le (U.linearH u) (E^k * X)
    rw [ht,norm_smul,Complex.norm_real,Real.norm_eq_abs] at he
    have hh := (le_abs_self _).trans (le_of_mul_le_mul_right he (norm_pos_iff.mpr h))
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at hh
    linarith [(div_lt_iff₀ hu).mp hk]
  classical
  have h := Nat.find_spec hz
  have hh : Nat.find hz ≠ 0 := by
    intro he
    rw [he,pow_zero,one_mul] at h
    exact hn h
  exact ⟨Nat.find hz - 1,Nat.find_min hz (by omega),by rwa [Nat.sub_add_cancel (by omega)]⟩

lemma down (hf : U.AdjointWeight F (-u)) (hx : U.HasWeight X η)
    (hb : adM E F = U.linearH u) (hz : E * X = 0) (k : ℕ) :
    E * (F^(k+1) * X) = ((((k:ℝ)+1)*(u ⬝ᵥ η - (k:ℝ)/2*(u ⬝ᵥ u)):ℝ):ℂ) • (F^k * X) := by
  have he : E*F = U.linearH u + F*E := sub_eq_iff_eq_add.mp hb
  have ht (k : ℕ) : E * (F^(k+1) * X) =
      ((u ⬝ᵥ (η + (k:ℝ) • (-u)):ℝ):ℂ) • (F^k * X) + F * (E * (F^k * X)) := by
    rw [pow_succ' F k,mul_assoc F,← mul_assoc E,he,add_mul,
      (weight hf hx k).linear u,mul_assoc F]
    rfl
  induction k with
  | zero => simp only [ht 0,Nat.cast_zero,zero_smul,add_zero,pow_zero,one_mul,hz,
      mul_zero,zero_div,zero_mul,sub_zero,zero_add]
  | succ k ih =>
    rw [ht (k+1),ih,mul_smul_comm,← mul_assoc F,← pow_succ',← add_smul,
      dotProduct_add,dotProduct_smul,dotProduct_neg,smul_eq_mul]
    congr 1
    push_cast
    ring

lemma length (hf : U.AdjointWeight F (-u)) (hx : U.HasWeight X η)
    (hb : adM E F = U.linearH u) (hz : E * X = 0) {k : ℕ}
    (hn : F^k * X ≠ 0) (ht : F^(k+1) * X = 0) :
    2 * (u ⬝ᵥ η) = (k:ℝ) * (u ⬝ᵥ u) := by
  have h := down hf hx hb hz k
  rw [ht,mul_zero] at h
  have hh := Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_right hn)
  have hh' := (mul_eq_zero.mp hh).resolve_left (by positivity)
  linarith

end StringWeight
end Kpz.ThermalCurrent
