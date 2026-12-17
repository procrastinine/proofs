import Kpz.ThermalTransport.ChangeState
import Kpz.ThermalTransport.StaticDecay

/-!
# A finite estimate for changing a register coupling

After tracing the register, the ratio of the Gibbs weights is a
physical observable localized near the coupling. A bound on connected
correlations with nearby observables then controls the effect of the
coupling on a distant test.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] {d n : ℕ} [NeZero d]
    {i : Fin (n+1)} {X Y : Joint α d (n+1)} {B : ℝ}

/-- A self-adjoint, bounded perturbation supported on one spin and
the register. -/
structure Perturbation (i : Fin (n+1)) (X : Joint α d (n+1)) (B : ℝ) : Prop where
  site : OnSite i X
  herm : Xᴴ = X
  bound : ‖X‖ ≤ B

omit [NeZero d] in
theorem Perturbation.nonneg (h : Perturbation i X B) : 0 ≤ B :=
  (norm_nonneg _).trans h.bound

variable (η : Bond d) (β : ℝ)

/-- Joint Hamiltonian with a free register. -/
def free (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :=
  siteHom α (Cfg d (n+1)) (η.HZ 0 (n+1))

theorem free_herm : (free η α n)ᴴ = free η α n := by
  rw [free,conjTranspose_siteHom,η.HZ_conjTranspose]

theorem Perturbation.hermitian (h : Perturbation i X B) :
    (free η α n + X)ᴴ = free η α n + X := by
  rw [Matrix.conjTranspose_add,free_herm,h.herm]

theorem relative_eq (i : Fin (n+1)) (X Y : Joint α d (n+1)) :
    relative (free η α n + X) (free η α n + Y) β = ratio η i X Y (-β) n := by
  rw [relative,ratio,patch_full,patch_full,neg_neg]
  rfl

theorem patch_away (hX : OnSite i X) {j : Fin (n+1)} {r : ℕ}
    (hj : r < (offset i j).natAbs) (a b : Fin d) :
    Commute (patch η i X r) (siteHom α _ ((siteMU j).E a b)) := by
  rw [patch]
  refine Commute.add_left (Commute.map (x := nearH η i r) (y := (siteMU j).E a b)
    (nearH_away η i hj a b) (siteHom α _)) ?_
  apply hX
  rw [siteMU_E]
  refine comm_loc_of_ne ?_ _
  intro he
  subst j
  simp [offset] at hj

theorem ratio_away (hX : OnSite i X) (hY : OnSite i Y) {j : Fin (n+1)} {r : ℕ}
    (hj : r < (offset i j).natAbs) :
    (siteMU j).Comm (ptrA (ratio η i X Y β r)) := by
  intro a b
  have h := (commute_weight _ β (patch_away η hX hj a b)).mul_left
    (commute_weight _ (-β) (patch_away η hY hj a b))
  rw [← Kpz.Rows.Finite.ptrA_mul_siteHom,← Kpz.Rows.Finite.ptrA_siteHom_mul]
  exact congrArg ptrA h.eq

variable [Nonempty α]

theorem Perturbation.relative_norm (h : Perturbation i X B) :
    ‖relative (free η α n) (free η α n + X) β‖ ≤ 2 * price η (-β) B := by
  have e := ratio_norm η i 0 X (-β) (zero_onSite _) h.site h.nonneg
    ((norm_zero).trans_le h.nonneg) h.bound n
  rw [← relative_eq,add_zero] at e
  exact e

theorem Perturbation.relative_inv (h : Perturbation i X B) :
    ‖relative (free η α n + X) (free η α n) β‖ ≤ 2 * price η (-β) B := by
  have e := ratio_norm η i X 0 (-β) h.site (zero_onSite _) h.nonneg
    h.bound ((norm_zero).trans_le h.nonneg) n
  rw [← relative_eq,add_zero] at e
  exact e

theorem Perturbation.relative_tail (h : Perturbation i X B) {r : ℕ} (hr : r ≤ n) :
    ‖relative (free η α n) (free η α n + X) β - ratio η i 0 X (-β) r‖ ≤
      price η (-β) B * (1/2)^r := by
  have e := ratio_tail η i 0 X (-β) (zero_onSite _) h.site h.nonneg
    ((norm_zero).trans_le h.nonneg) h.bound hr
  rw [← relative_eq,add_zero] at e
  exact e

def comparison (B : ℝ) := (2 * price η (-(β/2)) B)^2 * (2 * price η (-β) B)

theorem comparison_nonneg (B : ℝ) : 0 ≤ comparison η β B :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (price_pos _ _ _).le)

theorem Perturbation.compare (h : Perturbation i X B) (A : Joint α d (n+1)) :
    (gibbs (free η α n + X) β (Aᴴ*A)).re ≤
      comparison η β B * (gibbs (free η α n) β (Aᴴ*A)).re := by
  refine (second_moment _ _ β A (free_herm η) (h.hermitian η)).trans ?_
  have hp := gibbs_nonneg _ A β (free_herm η (α := α) (n := n))
  unfold comparison
  gcongr
  · exact h.relative_norm _ _
  · exact h.relative_inv _ _

theorem Perturbation.stability (h : Perturbation i X B) (A : Obs d (n+1))
    {r : ℕ} (hr : r ≤ n) {D : ℝ}
    (hD : ∀ W : Obs d (n+1), (∀ j, r < (offset i j).natAbs → (siteMU j).Comm W) →
      ‖W‖ ≤ 2 * price η (-β) B → ‖connected (η.HZ 0 (n+1)) β W A‖ ≤ D) :
    ‖gibbs (free η α n + X) β (siteHom α _ A) - gibbs (η.HZ 0 (n+1)) β A‖ ≤
      (2 * (price η (-β) B * (1/2)^r) * ‖A‖ + D) * (2 * price η (-β) B) := by
  have he : gibbs (free η α n) β (siteHom α _ A) = gibbs (η.HZ 0 (n+1)) β A := by
    rw [free,gibbs_joint,Kpz.Rows.Gate.ptrA_siteHomG]
  rw [← he,change _ _ _ _ (free_herm η) (h.hermitian η),norm_mul]
  refine mul_le_mul ?_ ((norm_gibbs_le _ _ _ (h.hermitian η)).trans (h.relative_inv η β))
    (norm_nonneg _) ?_
  · rw [free,connected_joint]
    let W := ptrA (ratio η i 0 X (-β) r)
    have hw := hD W (fun _ hj => ratio_away η _ (zero_onSite _) h.site hj)
      ((norm_ptrA _).trans (ratio_norm η i _ _ _ (zero_onSite _) h.site h.nonneg
        (by rw [norm_zero]; exact h.nonneg) h.bound _))
    let V := ptrA (relative (free η α n) (free η α n + X) β) - W
    have hv : ‖V‖ ≤ price η (-β) B * (1/2)^r := by
      unfold V W
      rw [← Kpz.Rows.Finite.ptrA_sub']
      exact (norm_ptrA _).trans (h.relative_tail η β hr)
    have h₁ := connected_add_left (η.HZ 0 (n+1)) β V W A
    rw [show V + W = ptrA (relative (free η α n) (free η α n + X) β) from sub_add_cancel _ _]
      at h₁
    refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) h₁)) ((norm_add_le _ _).trans
      (add_le_add ((norm_connected _ _ (η.HZ_conjTranspose _ _) _ _).trans ?_) hw))
    gcongr
  · have hD₀ := hD 0 (fun _ _ a b => by rw [Matrix.zero_mul,Matrix.mul_zero])
      (by rw [norm_zero]; exact mul_nonneg (by norm_num) (price_pos _ _ _).le)
    have hd := (norm_nonneg _).trans hD₀
    have := price_pos η (-β) B
    positivity

end Kpz.ThermalTransport.Auxiliary
