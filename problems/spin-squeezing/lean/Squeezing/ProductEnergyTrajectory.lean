module

public import Squeezing.ProductEnergyClosure
public import Squeezing.VelocityPath

@[expose] public section

/-!
# A comparison uniform in time

If the dynamics preserves the reference logarithm corrected by
the scaled perturbation, the corresponding discrepancy is exactly
transported by the unitary. Subtracting the correction in the final
ensemble gives the same linear inequality as in equilibrium.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise Ward Velocity
open GibbsSymmetry

variable {N : ℕ} {η ρ A B T H U : Op N} {β l M s C : ℝ}

theorem evolve_level (hu : U ∈ unitary (Op N)) {v : Space N} {x : ℂ}
    (he : A v = x • v) : evolve U A (U v) = x • U v := by
  have hh : (evolve U A) * U = U * A := by
    rw [evolve,mul_assoc,(Unitary.mem_iff.mp hu).1,mul_one]
  rw [←mul_apply_eq_comp,hh,mul_apply_eq_comp,he,map_smul]

def Frame.transport (a : Frame η A) (hu : U ∈ unitary (Op N)) :
    Frame (evolve U η) (evolve U A) where
  ι := a.ι
  finite := a.finite
  basis := a.basis.map (Unitary.linearIsometryEquiv ⟨U,hu⟩)
  p := a.p
  pos := a.pos
  sum := a.sum
  eigen i := evolve_level hu (a.eigen i)
  log_eigen i := evolve_level hu (a.log_eigen i)

theorem rms_dual (hu : U ∈ unitary (Op N)) (η T : Op N) :
    rms (evolve U η) T = rms η (star U*T*U) := by
  unfold rms Ward.prepared mean
  rw [evolve,star_mul,star_mul,star_star]
  simp only [mul_assoc]
  rw [cyclic U,←mul_assoc U (star U),(Unitary.mem_iff.mp hu).2,one_mul]
  simp only [mul_assoc]

theorem rms_evolve (hu : U ∈ unitary (Op N)) (η T : Op N) :
    rms (evolve U η) (evolve U T) = rms η T := by
  rw [rms_dual hu,evolve,←mul_assoc,←mul_assoc,(Unitary.mem_iff.mp hu).1,
    one_mul,mul_assoc,(Unitary.mem_iff.mp hu).1,mul_one]

theorem rms_translate (h : H.toLinearMap.IsSymmetric) (η T : Op N) (t : ℝ) :
    rms η (translate H T t) = rms (evolve (propagator H t) η) T :=
  (rms_dual (propagator_unitary h t) η T).symm

theorem conserved (hu : U ∈ unitary (Op N)) (hc : Commute U B) :
    evolve U B = B := by
  rw [evolve,hc.eq,mul_assoc,(Unitary.mem_iff.mp hu).2,mul_one]

theorem corrected (hu : U ∈ unitary (Op N)) (hc : Commute U (B-(β:ℂ) • T)) (A : Op N) :
    evolve U A - B = evolve U (A-B+(β:ℂ) • T) - (β:ℂ) • T := by
  rw [show A-B+(β:ℂ) • T = A-(B-(β:ℂ) • T) by abel]
  have hh : evolve U (A-(B-(β:ℂ) • T)) = evolve U A - evolve U (B-(β:ℂ) • T) := by
    rw [evolve,evolve,evolve,mul_sub,sub_mul]
  rw [hh,conserved hu hc]
  abel

theorem Frame.transported (a : Frame η A) (hu : U ∈ unitary (Op N))
    (hc : Commute U (B-(β:ℂ) • T)) (hβ : 0 ≤ β) :
    D₂ (evolve U η) (evolve U A) B ≤
      D₂ η A B + β*rms η T + β*rms (evolve U η) T := by
  have hp := (a.transport hu).positive
  rw [D₂,corrected hu hc]
  apply (prepared_sub hp).trans
  rw [prepared_smul hp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hβ]
  rw [show prepared (evolve U η) (evolve U (A-B+(β:ℂ) • T)) =
    rms η (A-B+(β:ℂ) • T) from rms_evolve hu _ _]
  apply add_le_add_left
  apply (prepared_add a.positive).trans
  rw [prepared_smul a.positive,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hβ]
  exact le_rfl

def trajectoryBound (β s l M C : ℝ) :=
  bound β s (C + β*(C/s+offset l s M) + β*offset l s M)

theorem Frame.uniform (a : Frame η A) (b : Frame ρ B)
    (hu : U ∈ unitary (Op N)) (hc : Commute U (B-(β:ℂ) • T))
    (hβ : 0 ≤ β) (hs : β < s) (hl : s < l)
    (hm : Exponential ρ T l M) (h₀ : D₂ η A B ≤ C) :
    D₂ (evolve U η) (evolve U A) B ≤ trajectoryBound β s l M C := by
  have hp := hβ.trans_lt hs
  have h₁ := (a.moment b hp hl hm).trans
    (add_le_add_left (div_le_div_of_nonneg_right h₀ hp.le) _)
  have h₂ := (a.transport hu).moment b hp hl hm
  apply absorb hβ hs
  linarith only [a.transported hu hc hβ,h₀,mul_le_mul_of_nonneg_left h₁ hβ,
    mul_le_mul_of_nonneg_left h₂ hβ]

theorem corrected_commute (H T : Op N) (β : ℝ) :
    Commute (H+T) (gibbsLog H β - (β:ℂ) • T) := by
  have he : gibbsLog H β - (β:ℂ) • T =
      (-β:ℂ) • (H+T) - (logZ H β:ℂ) • (1 : Op N) := by
    apply ContinuousLinearMap.ext
    intro v
    change ((-β:ℂ) • H v - (logZ H β:ℂ) • v) - (β:ℂ) • T v =
      (-β:ℂ) • (H v+T v) - (logZ H β:ℂ) • v
    rw [smul_add,neg_smul,neg_smul]
    abel
  rw [he]
  exact ((HybridQuench.commute_scalar (Commute.refl _) _).sub_left
    (HybridQuench.commute_scalar (Commute.one_left _) _)).symm

theorem Frame.trajectory (a : Frame η A) (hH : H.toLinearMap.IsSymmetric)
    (hT : T.toLinearMap.IsSymmetric) (hβ : 0 ≤ β) (hl : β < l)
    (hm : Exponential (Pointer.base H β) T l M)
    (h₀ : D₂ η A (gibbsLog H β) ≤ C) (t : ℝ) :
    D₂ (evolve (propagator (H+T) t) η) (evolve (propagator (H+T) t) A) (gibbsLog H β) ≤
      trajectoryBound β (middle β l) l M C :=
  a.uniform (gibbsFrame hH β) (propagator_unitary (A:=H+T) (hH.add hT) t)
    (propagator_commutes (corrected_commute H T β) t) hβ
    (middle_between hl).1 (middle_between hl).2 hm h₀

end Squeezing.ProductEnergy
