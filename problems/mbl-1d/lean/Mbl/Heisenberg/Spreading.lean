module

public import Mbl.Heisenberg.Polarization
public import Mbl.Heisenberg.Trials
public import Mbl.Limits.LocalSpectrum

/-!
# A deterministic bound for the spatial moment

After subtracting its mean each correction has zero trace. The same
is true of each current. Their squared Hilbert–Schmidt norms therefore
obey the same geometric estimate.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime Mbl.Transport Thermal
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {Λ : Finset ℤ} {G : Op Λ}

lemma hsSq_drift (hG : IsSelfAdjoint G) (A : Op Λ) (t : ℝ) :
    hsSq (orbit G A t - A) ≤ hsSq (linearChange G A t) := by
  have h := Mbl.Limits.Dynamics.drift (derivative hG A) t
  change ‖evolution hG t (pack A) - pack A‖ ≤ _ at h
  rw [evolution_pack, ← map_sub, mul_comm] at h
  have he : ‖pack (linearChange G A t)‖ =
      |t| * ‖pack (Complex.I • (G * A - A * G))‖ := by
    rw [linearChange,map_smul,norm_smul,Complex.norm_real, Real.norm_eq_abs]
  rw [← he] at h
  rw [hsSq,hsSq,← pack_norm_sq, ← pack_norm_sq]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)

lemma hsSq_corrected (hG : IsSelfAdjoint G) (X A : Op Λ) (t : ℝ) :
    hsSq (orbit G X t - X) ≤ 2 * hsSq (linearChange G (X + A) t) + 8 * hsSq A := by
  have he : orbit G X t - X =
      (orbit G (X + A) t - (X + A)) - (orbit G A t - A) := by
    simp only [orbit,mixedOrbit,mul_add,add_mul]
    abel
  have h := hsSq_sub_le (orbit G A t) A
  rw [hsSq_orbit hG.isHermitian] at h
  rw [he]
  refine (hsSq_sub_le _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hsSq_drift hG _ _) (by norm_num)) ?_)
  linarith

lemma linearChange_sum {F : ℤ → Op Λ} (G : Op Λ) (S : Finset ℤ) (t : ℝ) :
    linearChange G (∑ i ∈ S, F i) t = ∑ i ∈ S, linearChange G (F i) t := by
  simp only [linearChange, Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib,Finset.smul_sum]

variable {W ε : ℝ} {ω : ℤ → ℝ} {R s : ℤ → ℝ}

/-- Simultaneous corrections at the bonds suffice even when their
supports overlap. No choice of a largest gap is needed. -/
theorem motion_cumulative (t : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ x ∈ Λ, 2 * R x + 1 + |t| * ε ≤ s x)
    (hc : ∀ x ∈ Λ, NearCut Λ W ω x (R x) ε) :
    hsSq (orbit (H Λ W ω) (cumulative Λ) t - cumulative Λ) ≤
      60 * ∑ x ∈ Λ, s x ^ 3 := by
  have h1 (x : ℤ) (hx : x ∈ Λ) : 1 ≤ s x := by
    obtain ⟨y,l,hxy,hr,_⟩ := hc x hx
    have hxy' : (x:ℝ) ≤ y := by exact_mod_cast hxy
    linarith [Nat.cast_nonneg (α := ℝ) l,hs x hx,mul_nonneg (abs_nonneg t) hε]
  have h2 := fun x hx => (hc x hx).local_terms t hε (hs x hx)
  choose! F hF hJ using h2
  refine (hsSq_corrected (H_selfAdjoint _ _ _) _ (∑ i ∈ Λ, F i) t).trans ?_
  rw [cumulative, ← sum_add_distrib, linearChange_sum]
  linarith only [sum_local_terms h1 hF, sum_local_terms h1 hJ]

theorem finiteMoment_bound {a d : ℤ} (t : ℝ) (hε : 0 ≤ ε)
    (hs : ∀ x ∈ Finset.Icc a d, 2 * R x + 1 + |t| * ε ≤ s x)
    (hc : ∀ x ∈ Finset.Icc a d, NearCut (Finset.Icc a d) W ω x (R x) ε) :
    finiteMoment (Finset.Icc a d) W ω t ≤
      (240 * ∑ x ∈ Finset.Icc a d, s x ^ 3) / ((Finset.Icc a d).card : ℝ) := by
  rw [moment_identity]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [motion_cumulative t hε hs hc]

end Mbl.Heisenberg
