import Kpz.ThermalState.Coercivity
import Kpz.ThermalState.Embedding

/-!
# Spin fluctuations in the presence of a field

A conserved field on all sites commutes with the interaction. Seen from one site it therefore only rotates the
matrices on this site before the interaction acts on them. The lower bound on the fluctuations of a spin
then follows as without a field, with a constant that depends on the field but not on the volume.
-/

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {d n : ℕ}

theorem imaginary_split {X Y : Obs d n} (hc : Commute X Y) (t : ℝ) (A : Obs d n) :
    imaginary (X+Y) t A = imaginary X t (imaginary Y t A) := by
  rw [imaginary, imaginary, imaginary, weight_split hc, add_comm X Y, weight_split hc.symm]
  simp only [Matrix.mul_assoc]

theorem imaginary_loc (X : One d) (i : Fin n) (t : ℝ) (a : One d) :
    imaginary (loc i X) t (loc i a) = loc i (imaginary X t a) := by
  have h (s : ℝ) : weight (loc i X) s = loc i (weight X s) := weight_hom (Kpz.CurrentBound.locAlg i) X s
  rw [imaginary, h, h, loc_mul_loc, loc_mul_loc, imaginary]

variable [NeZero d] (η : Bond d) (β : ℝ) {f : One d} (i : Fin (n+1)) (q : One d)

/-- The field rotates a matrix on one site before the interaction acts on it. -/
theorem imaginary_field (hf : η.Conserves f) (a : One d) :
    imaginary (fieldEnergy η β f n) 1 (loc i a) = imaginary (η.HZ 0 (n+1)) β (loc i (imaginary (-f) 1 a)) := by
  have h₁ : fieldEnergy η β f n = β • η.HZ 0 (n+1) + (loc i (-f) + ∑ j ∈ univ.erase i, loc j (-f)) := by
    rw [Finset.add_sum_erase _ (fun j => loc j (-f)) (mem_univ i), fieldEnergy, sub_eq_add_neg]
    simp only [loc_neg, Finset.sum_neg_distrib]
  have h₂ : Commute (β • η.HZ 0 (n+1)) (loc i (-f) + ∑ j ∈ univ.erase i, loc j (-f)) := by
    rw [Finset.add_sum_erase _ (fun j => loc j (-f)) (mem_univ i)]
    simp only [loc_neg, Finset.sum_neg_distrib]
    exact ((η.HZ_comm_total hf 0 (n+1)).smul_left β).neg_right
  have h₃ (X : One d) : Commute (∑ j ∈ univ.erase i, loc j (-f)) (loc (r:=n+1) i X) :=
    Commute.sum_left _ _ _ fun j hj => loc_comm (ne_of_mem_erase hj) _ _
  rw [h₁, imaginary_split h₂, imaginary_split (h₃ _).symm, imaginary_of_commute _ _ _ (h₃ a), imaginary_loc,
    imaginary_scale]

/-- The factor by which a field on a site can enlarge the matrices on this site. -/
def fieldFactor (f : One d) : ℝ := Real.exp ‖f‖ * Real.exp ‖f‖

omit [NeZero d] in
theorem fieldFactor_pos (f : One d) : 0 < fieldFactor f := by
  unfold fieldFactor
  positivity

theorem norm_rotated (f : One d) (a b : Fin d) : ‖imaginary (-f) 1 (eu a b)‖ ≤ fieldFactor f := by
  have h (t : ℝ) (ht : |t| = 1) : ‖weight (-f) t‖ ≤ Real.exp ‖f‖ := by
    refine (norm_weight _ _).trans_eq ?_
    rw [ht, one_mul, norm_neg]
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) (h 1 abs_one) (norm_nonneg _) (Real.exp_pos _).le)
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_eu_le a b)).trans (h (-1) (by rw [abs_neg, abs_one]))

/-- Dual spins decorrelate exponentially in the presence of a field, uniformly in the volume. -/
theorem field_gram (hf : η.Conserves f) (hh : fᴴ = f) (hq : trace q = 0) (i j : Fin (n+1)) :
    let K := fieldEnergy η β f n
    ‖gibbs K 1 (dual K i 1 q * (dual K j 1 q)ᴴ)‖ ≤ (fieldFactor f * dualBound η β q)^2 * (1/2) ^ (offset i j).natAbs := by
  have hl := localityFactor_pos η β
  have hF := fieldFactor_pos f
  refine gram_of_local (fieldEnergy_herm η β hh n) hq (mul_nonneg hF.le (dualBound_nonneg η β q)) (fun i => ?_) (fun j r hr => ?_) i j
  · rw [dual_expansion]
    refine le_trans (norm_dual_expansion i q _ (2 * (fieldFactor f * localityFactor η β)) (by positivity) fun a b => ?_) ?_
    · rw [imaginary_field η β i hf]
      refine (norm_imaginary_loc η i β _).trans ?_
      gcongr
      exact norm_rotated f a b
    · unfold dualBound
      exact le_of_eq (by ring)
  · refine ⟨(d : ℂ)⁻¹ • ∑ a, ∑ b, imaginary (nearH η j r) β (loc j (imaginary (-f) 1 (eu a b))) * loc j (eu b a) * loc j qᴴ, fun i hi => ?_, ?_⟩
    · have hij : i ≠ j := by
        rintro rfl
        simp [offset] at hi
      have ho (X : One d) : (siteMU i).Comm (loc (r:=n+1) j X) := comm_loc_of_ne hij.symm X
      have hw (t : ℝ) : (siteMU i).Comm (weight (nearH η j r) t) := fun a b =>
        (commute_weight _ t (show Commute (nearH η j r) ((siteMU i).E a b) from nearH_away η j hi a b)).eq
      refine (siteMU i).comm_smul _ ((siteMU i).comm_sum _ fun a _ => (siteMU i).comm_sum _ fun b _ => ?_)
      exact (siteMU i).comm_mul ((siteMU i).comm_mul ((siteMU i).comm_mul ((siteMU i).comm_mul (hw _) (ho _)) (hw _)) (ho _)) (ho _)
    · rw [dual_expansion, ← smul_sub, ← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib, ← Matrix.sub_mul]
      refine le_trans (norm_dual_expansion j q _ (fieldFactor f * localityFactor η β * (1/2)^r) (by positivity) fun a b => ?_) ?_
      · rw [imaginary_field η β j hf]
        refine (norm_imaginary_loc_trunc η j β _ hr).trans ?_
        gcongr
        exact norm_rotated f a b
      · unfold dualBound
        rw [pow_succ]
        exact le_of_eq (by ring)

/-- The constant in the lower bound on spin fluctuations. -/
def fieldCoercivity (f : One d) := ‖ntr (qᴴ * q)‖^2 / (3 * (fieldFactor f * dualBound η β q)^2)

theorem fieldCoercivity_pos (f : One d) (hne : q ≠ 0) : 0 < fieldCoercivity η β q f := by
  have hr := re_ntr_conjTranspose_mul_self_pos q hne
  have ht : 0 < ‖ntr (qᴴ * q)‖ := lt_of_lt_of_le hr ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact div_pos (sq_pos_of_pos ht) (mul_pos (by norm_num) (sq_pos_of_pos (mul_pos (fieldFactor_pos f) (dualBound_pos η β q hne))))

/-- The spin covariance has a lower bound that does not depend on the volume. -/
theorem field_coercive (hf : η.Conserves f) (hh : fᴴ = f) (s : Finset (Fin (n+1))) (g : Fin (n+1) → ℂ) (hq : trace q = 0) (hne : q ≠ 0) :
    let K := fieldEnergy η β f n
    let Q := centered K 1 (weightedSpin s q g)
    fieldCoercivity η β q f * amplitudeSq s g ≤ (gibbs K 1 (Qᴴ * Q)).re :=
  coercive_gram 1 q s g (fieldEnergy_herm η β hh n) (mul_pos (fieldFactor_pos f) (dualBound_pos η β q hne))
    (field_gram η β q hf hh hq) hq fun i _ => (siteMU i).comm_smul _ (siteMU i).comm_one

end Kpz.ThermalState
