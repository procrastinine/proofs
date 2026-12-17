import Kpz.ThermalState.FusionRectangleSum
import Kpz.ThermalState.FusionSquareSum

/-!
# All incident transpositions on a rectangular path

The sum of their squared deviations is zero. Since transpositions
act by Hermitian matrices, this proves the scalar identity separately
at every slot, in every unitary representation of the symmetric group.
-/

noncomputable section

open Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Yangian Kpz.ThermalVertex
open Kpz.Profile.Scatter Matrix Finset Equiv
open scoped Topology BigOperators Kronecker

namespace Kpz.ThermalState.Fusion

variable {n d a s b m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {p q : Fin n}

open scoped ComplexOrder

theorem incident_difference {R : Type*} [Ring R] [Algebra ℂ R]
    (S : Perm (Fin n) →* R) (z : ℂ) :
    ∑ p, (incident S univ p - z • 1)^2 =
      ∑ p, ((3:ℂ) • (jucys S p)^2 - (p.val:ℂ) • 1 -
        (4*z) • jucys S p + z^2 • 1) := by
  have he (x : R) : (x - z • (1:R))^2 = x^2 - z • (2*x) + z^2 • 1 := by
    rw [pow_two,pow_two,pow_two,sub_mul,mul_sub,mul_sub,smul_mul_assoc,mul_smul_comm,
      mul_smul_comm,smul_mul_assoc,one_mul,one_mul,mul_one,two_mul,smul_add,smul_smul]
    abel
  obtain ⟨h₁,h₂⟩ := Incident.moments S univ (fun _ _ _ _ => mem_univ _)
  simp only [he,sum_add_distrib,sum_sub_distrib,← Finset.smul_sum,← Finset.mul_sum,h₂,h₁]
  have hm (x : R) : z • (2*(2*x)) = (4*z) • x := by
    rw [two_mul,two_mul,smul_add,smul_add]
    module
  rw [hm]
  simp only [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_one]
  rw [show (3:ℂ) = ((3:ℕ):ℂ) by norm_num, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  norm_num

theorem PathSpace.incident_action {S : Perm (Fin (b*m)) →* Mat α} {v : α → ℂ}
    (h : PathSpace S (pathContents b m) v) (hS : ∀ p q, (S (swap p q))ᴴ = S (swap p q))
    (p : Fin (b*m)) :
    incident S univ p *ᵥ v = ((m:ℂ)-b) • v := by
  unfold PathSpace at h
  let z := (m:ℂ)-b
  let W (q) := incident S univ q - z • 1
  have hh (q) : (W q)ᴴ = W q := by
    simp only [W,incident,conjTranspose_sub,conjTranspose_sum,hS,conjTranspose_smul,
      z,conjTranspose_one,Complex.star_def,map_sub,map_natCast]
  have hz : (∑ q, (W q)^2) *ᵥ v = 0 := by
    unfold W
    rw [incident_difference,Matrix.sum_mulVec]
    simp only [pow_two,Matrix.add_mulVec,Matrix.sub_mulVec,smul_mulVec,one_mulVec,
      ← mulVec_mulVec,h,mulVec_smul,smul_smul,← sub_smul,← add_smul,← Finset.sum_smul]
    simp only [z,← pow_two,rectangle_sum,zero_smul]
  have hc : (∑ q, star (W q *ᵥ v) ⬝ᵥ (W q *ᵥ v)) = 0 := by
    simp only [star_mulVec,← dotProduct_mulVec,hh,mulVec_mulVec,← pow_two,
      ← dotProduct_sum,← Matrix.sum_mulVec,hz,dotProduct_zero]
  have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => dotProduct_star_self_nonneg _)).mp hc p
    (mem_univ _)
  rw [dotProduct_star_self_eq_zero] at he
  unfold W at he
  rw [Matrix.sub_mulVec,smul_mulVec,one_mulVec] at he
  exact sub_eq_zero.mp he

lemma slotPerm_herm (p q : Fin n) : (slotPerm α d n (swap p q))ᴴ = slotPerm α d n (swap p q) := by
  change ((permuteSlots α d (swap p q)).permMatrix ℂ)ᴴ = _
  rw [conjTranspose_permMatrix]
  have h : (permuteSlots α d (swap p q))⁻¹ = permuteSlots α d (swap p q) := by
    ext <;> rfl
  rw [h]
  rfl

end Kpz.ThermalState.Fusion
