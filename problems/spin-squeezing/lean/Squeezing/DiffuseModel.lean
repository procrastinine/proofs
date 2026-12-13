module

public import Squeezing.DiffuseField
public import Squeezing.GraphCostReflection
public import Squeezing.VelocityPointerContrast
public import Squeezing.SpectrumPairs

@[expose] public section

/-!
# An arbitrary rotational interaction with a longitudinal perturbation
-/

noncomputable section
namespace Squeezing.DiffuseSpin
open Filter ChainOperators Exchange Mixed
open scoped Topology InnerProductSpace

variable {N : ℕ} {p : ℝ}

open GraphEnergy SpinTraces HybridCasimir OAT TowerIdentity Velocity GuardHilbert Conjecture
open Ward hiding ad
variable {H A : Op N} {k : ℕ} {J R t : ℝ}
open MixedNoise GraphEnergy.Thermal
variable {B : Op N}
open Parity HybridProduct GraphCost
variable {K : Op N} {T : Mat N} {L : ℝ}

def deformation (T : Mat N) := ((1/2:ℝ):ℂ) • component Z T

def system (K : Op N) (T : Mat N) := K + deformation T

def weights (T : Mat N) (i j : Fin N) := |T i j|

structure Bonds (T : Mat N) (L : ℝ) : Prop where
  symm : T.IsSymm
  hollow : ∀ i, T i i = 0
  positive : 0 ≤ L
  rows : ∀ i, ∑ j, |T i j| ≤ L

theorem Bonds.weight (hb : Bonds T L) : Schur (weights T) L := by
  refine ⟨hb.positive,fun _ _ => abs_nonneg _,hb.rows,fun i => ?_⟩
  exact (Finset.sum_congr rfl (fun j _ => congrArg abs (hb.symm.apply i j))).le.trans (hb.rows i)

theorem component_expansion (hb : Bonds T L) {D : Single} (hd : Axis D) :
    Expansion (component D T) 2 L (L*N) := by
  let F i j := (T i j:ℂ) • (site D i * site D j)
  let S : Fin N → Finset (Fin N) := fun i => {i}
  have he : OnSite S (fun i => ‖site D i‖) (1/2) := by
    intro i
    simpa [S] using hd.site_norm i
  have hT : ∑ j : Fin N, ‖site D j‖ ≤ (N:ℝ) := by
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin N) _ =>
      (hd.site_norm i).trans (by norm_num : (1:ℝ)/2 ≤ 1)))
  have h : Expansion (component D T) (1+1) (L*(1/2)+L*(1/2)) (L*N) := by
    apply Expansion.pairs (X:=site D) (Y:=site D) F hb.positive hb.positive
      (by norm_num) (by norm_num) he he hT
      (fun _ => le_of_eq (Finset.card_singleton _)) (fun _ => le_of_eq (Finset.card_singleton _))
      (fun _ => Finset.singleton_nonempty _)
    · exact fun i j => .smul _ (.mul (.smul _ (.site _ (by simp [S])))
        (.smul _ (.site _ (by simp [S]))))
    · intro i
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb.rows i) (norm_nonneg _))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [F]
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (abs_nonneg _)
      exact mul_le_of_le_one_right (norm_nonneg _) ((hd.site_norm _).trans (by norm_num))
    intro j
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb.weight.column j) (norm_nonneg _))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [F,weights]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((hd.site_norm _).trans (by norm_num)))) (abs_nonneg _)
  rwa [show L*(1/2)+L*(1/2) = L by ring] at h

theorem system_expansion (hk : Expansion K k J R) (hb : Bonds T L) :
    Expansion (system K T) (max k 2) (J+L) (R+L*N) := by
  have hz := (component_expansion hb z_axis).smul ((1/2:ℝ):ℂ)
  have hs : ‖((1/2:ℝ):ℂ)‖ ≤ 1 := by norm_num
  have hl := hb.positive
  exact (hk.grow (le_max_left _ _) le_rfl le_rfl).add (hz.grow (le_max_right _ _)
    (mul_le_of_le_one_left hl hs) (mul_le_of_le_one_left (by positivity) hs))

theorem system_symmetric (hk : Rotational K) (T : Mat N) :
    (system K T).toLinearMap.IsSymmetric := by
  have hs : star K = K := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hk.symmetric
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (K+deformation T) = K+deformation T
  rw [star_add K (deformation T),hs,deformation,star_smul,component_star z_axis,
    Complex.star_def,Complex.conj_ofReal]

theorem system_charge (hk : Rotational K) (T : Mat N) :
    Commute (system K T) (jz N) := by
  apply hk.z.add_left
  apply HybridQuench.commute_scalar
  apply Commute.symm
  have he : ad (jz N) (component Z T) = 0 := by
    simp only [component,map_sum,map_smul,longitudinal_fixed]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    ext v x
    simp [smul_apply]
  exact sub_eq_zero.mp he

theorem system_reflection (hk : Rotational K) (T : Mat N) (v : Space N) :
    allX N (system K T v) = system K T (allX N v) := by
  have hz : ∀ b c, Z (!b) (!c) = (-1:ℂ)*Z b c := by
    intro b c;cases b <;> cases c <;> simp [Z,OAT.sign]
  simp only [system,deformation,add_apply,map_add,smul_apply,map_smul,
    rotational_reflection hk,component_reflection hz (by norm_num)]

end Squeezing.DiffuseSpin
