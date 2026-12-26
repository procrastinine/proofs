import Kpz.Ballistic.JointSize
import Kpz.ThermalDefect.Last

/-!
# Correlations with a boundary insertion

Center the boundary observable in the perturbed state before changing
the weight. The relative exponential times this observable has mean
zero in the free state. Truncation and the normalized register trace
then leave a physical observable close to the boundary.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
variable {i : Fin (n+1)} {X E : Joint α d (n+1)} {B : ℝ} {r : ℕ}
open Kpz.Rows.Finite

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H K : Matrix ι ι ℂ} (β : ℝ)

lemma insert_center (hH : Hᴴ = H) (hK : Kᴴ = K) (T A : Matrix ι ι ℂ) :
    connected K β T A = connected H β (relative H K β * centered K β T) A *
      gibbs K β (relative K H β) := by
  have hn := partition_ne_zero H β hH
  have hk := partition_ne_zero K β hK
  have he : gibbs K β (centered K β T) = 0 := by
    rw [centered,gibbs_sub,gibbs_smul,gibbs_one K β hK,mul_one,sub_self]
  have h (D : Matrix ι ι ℂ) :
      gibbs H β (relative H K β * D) * gibbs K β (relative K H β) = gibbs K β D := by
    rw [Auxiliary.normalizer,gibbs,gibbs,← Matrix.mul_assoc,relative_mul]
    field_simp
  rw [← gibbs_centered_mul,connected,Matrix.mul_assoc,sub_mul,h,
    mul_right_comm (gibbs H β _),h,he,zero_mul,sub_zero]

lemma centered_le (hK : Kᴴ = K) (T : Matrix ι ι ℂ) :
    ‖centered K β T‖ ≤ 2 * ‖T‖ := by
  rw [centered,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,norm_one,mul_one]
  exact norm_gibbs_le _ _ _ hK
end

omit [Nonempty α] [NeZero d] in
lemma centered_on (h : OnSite i E) (H : Joint α d (n+1)) (β : ℝ) :
    OnSite i (centered H β E) := by
  intro A ha
  exact (h A ha).sub_left ((Commute.one_left _).smul_left _)

variable (η : Bond d) (β : ℝ)

omit [Nonempty α] in
lemma inserted_away (hx : OnSite i X) (he : OnSite i E) {j : Fin (n+1)}
    (hj : r < (offset i j).natAbs) :
    (siteMU j).Comm (ptrA (ratio η i 0 X (-β) r * E)) := by
  intro a b
  have ht := (commute_weight _ (-β) (patch_away η (zero_onSite (α:=α) i) hj a b)).mul_left
    (commute_weight _ (- -β) (patch_away η hx hj a b))
  have ht' := ht.mul_left (he _ (by
    rw [siteMU_E]
    refine comm_loc_of_ne ?_ _
    intro h
    subst j
    simp [offset] at hj))
  rw [← ptrA_mul_siteHom,← ptrA_siteHom_mul]
  exact congrArg ptrA ht'.eq


lemma end_insert (hx : Perturbation i X B) (he : OnSite i E) (hr : r ≤ n)
    (A : Obs d (n+1)) {D : ℝ} (hd : 0 ≤ D)
    (hD : ∀ W : Obs d (n+1), (∀ j, r < (offset i j).natAbs → (siteMU j).Comm W) →
      ‖connected (η.HZ 0 (n+1)) β W A‖ ≤ D * ‖W‖ * ‖A‖) :
    ‖connected (free η α n + X) β E (siteHom α _ A)‖ ≤
      8 * price η (-β) B ^ 2 * ((1/2)^r+D) * ‖E‖ * ‖A‖ := by
  let K := free η α n + X
  let T := centered K β E
  let W := ptrA (ratio η i 0 X (-β) r * T)
  let V := ptrA (relative (free η α n) K β * T) - W
  let P := price η (-β) B
  have hp : 0 < P := price_pos _ _ _
  have ht : ‖T‖ ≤ 2 * ‖E‖ := centered_le β (hx.hermitian η) _
  have hw : ‖W‖ ≤ (2*P) * (2*‖E‖) :=
    (norm_ptrA _).trans ((norm_mul_le _ _).trans
      (mul_le_mul (ratio_norm η i _ _ _ (zero_onSite _) hx.site hx.nonneg
        (by rw [norm_zero]; exact hx.nonneg) hx.bound _) ht (norm_nonneg _) (by positivity)))
  have hv : ‖V‖ ≤ (P * (1/2)^r) * (2*‖E‖) := by
    unfold V W
    rw [← ptrA_sub',← Matrix.sub_mul]
    exact (norm_ptrA _).trans ((norm_mul_le _ _).trans
      (mul_le_mul (hx.relative_tail η β hr) ht (norm_nonneg _) (by positivity)))
  have h₁ := hD W (fun _ hj => inserted_away η β hx.site (centered_on he K β) hj)
  have h₂ := norm_connected _ β (η.HZ_conjTranspose 0 (n+1)) V A
  rw [insert_center β (free_herm η) (hx.hermitian η),norm_mul,free,connected_joint]
  have hm : ‖gibbs K β (relative K (free η α n) β)‖ ≤ 2*P :=
    (norm_gibbs_le _ _ _ (hx.hermitian η)).trans (hx.relative_inv η β)
  change ‖connected (η.HZ 0 (n+1)) β (ptrA (relative (free η α n) K β * T)) A‖ * _ ≤ _
  rw [← show V+W = ptrA (relative (free η α n) K β * T) from sub_add_cancel _ _,
    connected_add_left]
  refine (mul_le_mul ((norm_add_le _ _).trans (add_le_add h₂ h₁)) hm
    (norm_nonneg _) (by positivity)).trans ?_
  refine le_trans (b := (2 * ((P*(1/2)^r)*(2*‖E‖)) * ‖A‖ +
    D * ((2*P)*(2*‖E‖)) * ‖A‖) * (2*P)) (by gcongr) ?_
  unfold P
  exact le_of_eq (by ring)

end Kpz.Ballistic
