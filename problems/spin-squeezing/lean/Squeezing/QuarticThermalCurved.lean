module

public import Squeezing.QuarticThermalLevels
public import Squeezing.QuarticThermalEnergy

@[expose] public section

/-!
# Gibbs bounds for sector-dependent quadratic curvature

If two commuting rotational invariants $K,L$ determine the energy
$K+LQ^2/N+Q^4/N^3$, a lower bound on $L$ outside a thermally rare
subspace suffices for a linear bound on the second charge moment.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {K L : Op N}

def curved (K L : Op N) : Op N :=
  K + profile N (potential N 0) + (profile N (potential N 1) - profile N (potential N 0)) * L

theorem curved_conserved (hK : Rotational K) (hL : Rotational L) :
    Commute (curved K L) (jz N) :=
  (hK.z.add_left (profile_charge _ _)).add_left
    (((profile_charge _ _).sub_left (profile_charge _ _)).mul_left hL.z)

theorem curved_symmetric (hK : Rotational K) (hL : Rotational L) :
    (curved K L).toLinearMap.IsSymmetric := by
  intro u v
  have hk : ⟪K u,v⟫_ℂ = ⟪u,K v⟫_ℂ := hK.symmetric u v
  have hp (b : ℝ) (w : Space N) : ⟪profile N (potential N b) w,v⟫_ℂ =
      ⟪w,profile N (potential N b) v⟫_ℂ := profile_symmetric N (potential N b) w v
  have hl (b : ℝ) : ⟪L u,profile N (potential N b) v⟫_ℂ =
      ⟪u,profile N (potential N b) (L v)⟫_ℂ := by
    apply (hL.symmetric u _).trans
    exact congrArg (fun A : Op N => ⟪u,A v⟫_ℂ) (Rotational.commute_profile hL.z _).eq
  change ⟪K u + profile N (potential N 0) u +
      (profile N (potential N 1) (L u) - profile N (potential N 0) (L u)),v⟫_ℂ =
    ⟪u,K v + profile N (potential N 0) v +
      (profile N (potential N 1) (L v) - profile N (potential N 0) (L v))⟫_ℂ
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,hk,hp,hl]

namespace Levels

variable (s : Levels K L)

def energy (i : Fin (2^N)) : ℝ := s.E i + potential N (s.b i) (s.m i)

def weight (β : ℝ) (i : Fin (2^N)) : ℝ := Real.exp (-β*s.energy i)

def mass (β : ℝ) (p : Fin (2^N) → Prop) [DecidablePred p] : ℝ :=
  (∑ i, if p i then s.weight β i else 0)/(∑ i, s.weight β i)

theorem positive (β : ℝ) (i : Fin (2^N)) : 0 < s.weight β i := Real.exp_pos _

theorem partition_pos (β : ℝ) : 0 < ∑ i, s.weight β i := by
  let : NeZero (2^N) := ⟨by positivity⟩
  exact Finset.sum_pos (fun i _ => s.positive β i) Finset.univ_nonempty

theorem he (i : Fin (2^N)) : curved K L (s.B i) = (s.energy i:ℂ) • s.B i := by
  have ha : s.energy i = s.E i + potential N 0 (s.m i) +
      s.b i * (potential N 1 (s.m i) - potential N 0 (s.m i)) := by
    unfold energy potential
    ring
  change K (s.B i) + profile N (potential N 0) (s.B i) +
    ((profile N (potential N 1) - profile N (potential N 0)) (L (s.B i))) = _
  rw [s.hE,s.hb,map_smul,sub_apply,profile_eigen _ (s.hm i),profile_eigen _ (s.hm i),
    ←sub_smul,smul_smul,←add_smul,←add_smul,ha]
  push_cast
  rfl

theorem axial (i : Fin (2^N)) : expval ((jz N)^2) (s.B i) = s.m i^2 := by
  apply level_expval _ _ _ (s.B.norm_eq_one i)
  change jz N (jz N (s.B i)) = _
  rw [s.hm,map_smul,s.hm,smul_smul,Complex.ofReal_pow,pow_two]

theorem plane (i : Fin (2^N)) : expval (planar N) (s.B i) = s.r i+s.m i :=
  level_expval _ _ _ (s.B.norm_eq_one i) (planar_eigen (s.hm i) (s.hr i))

theorem casimir (i : Fin (2^N)) :
    expval (HybridCasimir.casimir N) (s.B i) = s.r i+s.m i+s.m i^2 := by
  change expval (planar N+(jz N)^2) (s.B i) = _
  rw [form_add,s.plane,s.axial]

theorem charge_cap (i : Fin (2^N)) : |s.m i| ≤ (N:ℝ)/2 := by
  have he : expval (profile N (fun m => |m|)) (s.B i) = |s.m i| :=
    level_expval _ _ _ (s.B.norm_eq_one i) (profile_eigen (fun m => |m|) (s.hm i))
  rw [←he]
  apply le_trans _ (profile_const ((N:ℝ)/2) _ (s.B.norm_eq_one i)).le
  exact profile_compare _ _ (fun _ h => h) _

theorem gibbs_formula (β : ℝ) (A : Op N) :
    gibbs (curved K L) A β =
      (∑ i, s.weight β i * expval A (s.B i))/(∑ i, s.weight β i) :=
  gibbs_diagonal _ _ _ _ _ s.he

theorem plane_bound (hb : ∀ i, 0 ≤ s.b i) (β : ℝ) (hβ : 0 ≤ β) :
    2 * gibbs (curved K L) ((jz N)^2) β ≤ gibbs (curved K L) (planar N) β := by
  rw [s.gibbs_formula,s.gibbs_formula,←mul_div_assoc]
  simp_rw [s.axial,s.plane]
  apply div_le_div_of_nonneg_right _ (s.partition_pos β).le
  rw [s.sum_sectors _ |>.symm,s.sum_sectors (fun i => s.weight β i * (s.r i + s.m i)) |>.symm,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  have hw (i : {i // s.b i = s.b j}) : s.weight β i =
      Real.exp (-β*(s.E i + potential N (s.b j) (s.m i))) := by
    rw [weight,energy,i.property]
  simp_rw [hw]
  exact outward (s.sector (s.b j)) (potential N (s.b j)) (potential_outward _ (hb j)) β hβ

end Levels
end Squeezing.QuarticThermal
