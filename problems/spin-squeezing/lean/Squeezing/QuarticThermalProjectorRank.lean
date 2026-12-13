module

public import Squeezing.QuarticThermalSplitModel
public import Squeezing.HybridGibbs

@[expose] public section

/-!
# A trace bound for the symmetric subspace

Configurations with the same number of up spins are related by a site
permutation. Each of the $N+1$ possible counts therefore contributes
at most one to the trace of the symmetrizer.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators ChainProjection Exchange HybridGibbs Conjecture

variable {N : ℕ}

def upCount (x : Config N) : Fin (N+1) :=
  ⟨Fintype.card {i // x i = true},Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))⟩

theorem same_orbit {x y : Config N} (h : upCount x = upCount y) : SameOrbit x y := by
  have ht : Fintype.card {i // x i = true} = Fintype.card {i // y i = true} :=
    congrArg Fin.val h
  have hc (z : Config N) : Fintype.card {i // z i = false} =
      N - Fintype.card {i // z i = true} := by
    simpa using Fintype.card_subtype_compl (fun i => z i = true)
  have hcard (a : Bool) : Fintype.card {i // y i = a} = Fintype.card {i // x i = a} := by
    cases a
    · rw [hc,hc,ht]
    · exact ht.symm
  let e (a : Bool) : {i // y i = a} ≃ {i // x i = a} := Fintype.equivOfCardEq (hcard a)
  exact ⟨Equiv.ofFiberEquiv e,funext (fun i => (Equiv.ofFiberEquiv_map e i).symm)⟩

theorem orbit_kernel_diag (x : Config N) :
    (projector N (EuclideanSpace.single x (1:ℂ)) x).re = ((orbit x).card : ℝ)⁻¹ := by
  classical
  have h : SameOrbit x x := ⟨Equiv.refl _,rfl⟩
  rw [projector_coord]
  simp [project,kernel,h,←Complex.ofReal_natCast,
    ←Complex.ofReal_inv]

theorem projector_trace (N : ℕ) : (basisTrace (projector N)).re ≤ (N:ℝ)+1 := by
  classical
  have hf (k : Fin (N+1)) : (∑ x : {x : Config N // upCount x = k},
      ((orbit x.val).card : ℝ)⁻¹) ≤ 1 := by
    let C := Fintype.card {x : Config N // upCount x = k}
    apply le_trans (b := ∑ _ : {x : Config N // upCount x = k}, (C:ℝ)⁻¹)
    · apply Finset.sum_le_sum
      intro x _
      have hn : 0 < C := Fintype.card_pos_iff.mpr ⟨x⟩
      have hle : C ≤ (orbit x.val).card := by
        unfold C
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          same_orbit (x.property.trans (Finset.mem_filter.mp hy).2.symm)⟩
      exact inv_anti₀ (by exact_mod_cast hn) (by exact_mod_cast hle)
    · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change (C:ℝ) * (C:ℝ)⁻¹ ≤ 1
      by_cases h : (C:ℝ) = 0
      · simp [h]
      · rw [mul_inv_cancel₀ h]
  unfold basisTrace
  rw [Complex.re_sum]
  simp_rw [orbit_kernel_diag]
  rw [←Fintype.sum_fiberwise upCount]
  exact (Finset.sum_le_sum (fun k _ => hf k)).trans_eq (by simp)

end Squeezing.QuarticThermal
