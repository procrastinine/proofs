module

public import Squeezing.WeightedTorqueForm

@[expose] public section

/-!
# Commutators of nonuniform quadratic spin terms

When both derivatives fall on one spin, the other spin contributes a
field. The two mixed terms use the array bound on each first derivative.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

namespace LocalTorque

theorem star_first (h : LocalTorque W T a) (ha : Axis A) :
    ArrayBound W (fun i => star (ad T (site A i))) a := by
  refine ⟨h.nonneg,fun v => ?_⟩
  simp only [ad_star h.hermitian,ha.site_star,neg_apply,norm_neg]
  exact (h.site_bound ha).estimate v

theorem star_second (h : LocalTorque W T a) (ha : Axis A) :
    ArrayBound W (fun i => star (ad T (ad T (site A i)))) (4*a^2) := by
  simp only [ad_star h.hermitian,ha.site_star,map_neg,neg_neg]
  exact h.second ha

theorem single_form (h : LocalTorque W T a) (hs : W.IsSymm) (ha : Axis A) (hb : Axis B) :
    FormBound W (ad T (Sharp.bilinear A B W)) (2*a) := by
  change FormBound W (ad T (pairing W (site A) (site B))) _
  rw [ad_pairing]
  exact ((form_right (h.star_first ha) hb).add (form_left hs ha (h.site_bound hb))).mono
    (by linarith)

theorem double_form (h : LocalTorque W T a) (hw : Profile W) (ha : Axis A) (hb : Axis B) :
    FormBound W (ad T (ad T (Sharp.bilinear A B W))) (12*a^2) := by
  change FormBound W (ad T (ad T (pairing W (site A) (site B)))) _
  rw [ad_pairing,map_add,ad_pairing,ad_pairing]
  have hm := form_mixed hw (h.star_first ha) (h.site_bound hb)
  exact (((form_right (h.star_second ha) hb).add hm).add
    (hm.add (form_left hw.symm ha (h.second hb)))).mono (by linarith)

end LocalTorque

end Squeezing.WeightedTorque
