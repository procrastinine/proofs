import TauCeti.Algebra.Lie.GeneralLinear.Carrier
import Mathlib.Algebra.Lie.Quotient
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open TauCeti Module
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Kpz.Inputs

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
  [LieRingModule (Matrix (Fin n) (Fin n) K) M]
  [LieModule K (Matrix (Fin n) (Fin n) K) M] [FiniteDimensional K M]
  {μ : Fin n → K} {v : M}

theorem highestWeight_subtype (P : LieSubmodule K (Matrix (Fin n) (Fin n) K) M)
    (hv : IsGlHighestWeightVector μ v) (hP : v ∈ P) :
    IsGlHighestWeightVector μ (⟨v, hP⟩ : P) := by
  apply isGlHighestWeightVector_iff.mpr
  exact ⟨fun h => hv.ne_zero (congrArg Subtype.val h),
    fun i => Subtype.ext (hv.lie_single_self_eq_smul i),
    fun _ _ hij => Subtype.ext (hv.lie_single_eq_zero hij)⟩

/-- A module attaining the minimum possible dimension for its highest weight is irreducible. -/
theorem eq_bot_or_top_of_highestWeight_finrank
    (hv : IsGlHighestWeightVector μ v)
    (hdim : finrank K M = finrank K (glIrreducible n μ))
    (P : LieSubmodule K (Matrix (Fin n) (Fin n) K) M) :
    P = ⊥ ∨ P = ⊤ := by
  by_cases hP : v ∈ P
  · right
    have lo := finrank_glIrreducible_le (highestWeight_subtype P hv hP)
    rw [← hdim] at lo
    have ht := P.toSubmodule.eq_top_of_finrank_eq (le_antisymm P.toSubmodule.finrank_le lo)
    exact LieSubmodule.toSubmodule_injective ht
  · left
    have hq := hv.map (LieSubmodule.Quotient.mk' P)
      (fun h => hP ((LieSubmodule.Quotient.mk_eq_zero P).mp h))
    have lo := finrank_glIrreducible_le hq
    rw [← hdim] at lo
    have hd := P.toSubmodule.finrank_quotient_add_finrank
    change finrank K (M ⧸ P.toSubmodule) + finrank K P = finrank K M at hd
    change finrank K M ≤ finrank K (M ⧸ P.toSubmodule) at lo
    have hz : finrank K P = 0 := by omega
    exact LieSubmodule.toSubmodule_injective ((Submodule.finrank_eq_zero.mp hz))

end Kpz.Inputs
