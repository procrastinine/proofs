module

public import Quench.Protocol.Insert

/-!
# A fixed-system majorant for the unfinished expansion

Contractivity of the free heat intervals leaves only the
operator norms of the marks. Uniform boundedness of the incoming
path on the unit interval is needed only on the fixed basis.
These bounds depend on the system and serve to prove the finite
identity before any scaling limit.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory
open scoped InnerProductSpace

variable {n : ℕ} {x : Angles n} {C R M : ℝ}

theorem Ordered.power_le (ho : Ordered x) (hc : 0 ≤ C) :
    C^n ≤ orderEnvelope C 0 n x := by
  by_cases hn : n = 0
  · subst n; simp [orderEnvelope,envelope]
  simpa [gapProduct,orderEnvelope] using ho.gap_domination
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : (0:ℝ) < n) hc 0 1

variable {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Density H} {U : ℝ → H →ₗ[ℂ] H} {A : Fin n → H →ₗ[ℂ] H}

theorem State.Faithful.heat_contraction (h : ρ.Faithful) {z : ℂ} (hz : 0 ≤ z.re) :
    Contractive (ρ.heat z) := by
  have he : ρ.heat z = ρ.heatFactor.op z := by
    unfold State.heat PowerFactor.op
    refine congrArg (spectralMap ρ.basis) ?_
    funext i
    simp [PowerFactor.coeff,State.heatFactor,(h i).ne']
  rw [he]
  exact ρ.heatFactor.contraction hz

theorem chronology_bound (hc : 0 ≤ C) (h : ∀ j v, ‖A j v‖ ≤ C * ‖v‖) (v : H) :
    ‖chronology A v‖ ≤ C^n * ‖v‖ := by
  induction n generalizing v with
  | zero => simp [chronology_empty]
  | succ n ih =>
    rw [chronology_first,mul_apply_eq_comp,pow_succ,mul_assoc]
    exact (ih (A := fun j => A j.succ) (fun j => h j.succ) _).trans
      (mul_le_mul_of_nonneg_left (h 0 _) (pow_nonneg hc _))

theorem Ordered.marked_bound (ho : Ordered x) (hρ : ρ.Faithful) (hc : 0 ≤ C)
    (h : ∀ j v, ‖A j v‖ ≤ C * ‖v‖) (v : H) :
    ‖marked ρ x A v‖ ≤ C^n * ‖v‖ := by
  apply chronology_bound hc
  intro j u
  rw [mul_apply_eq_comp]
  exact (hρ.heat_contraction (ofReal_re _ ▸ (ho.postGap_pos j).le) _).trans (h j u)

def PathBound (ρ : Density H) (U : ℝ → H →ₗ[ℂ] H) (M : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ j, ‖U t (ρ.basis j)‖ ≤ M

def PathContinuous (U : ℝ → H →ₗ[ℂ] H) := ∀ v, Continuous (fun s => U s v)

theorem PathContinuous.bound (h : PathContinuous U) (ρ : Density H) :
    ∃ M : ℝ, 0 ≤ M ∧ PathBound ρ U M := by
  choose D hd using fun j => (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h (ρ.basis j)).continuousOn
  obtain ⟨M,hm⟩ := Finite.exists_le D
  exact ⟨max 0 M,le_max_left _ _,fun t ht j => (hd j t ht).trans
    ((hm j).trans (le_max_right _ _))⟩

theorem Ordered.marked_trace_bound (ho : Ordered x) (hρ : ρ.Faithful) (hc : 0 ≤ C)
    (h : ∀ j v, ‖A j v‖ ≤ C * ‖v‖) (hu : PathBound ρ U M) :
    ‖LinearMap.trace ℂ H (marked ρ x A * U (firstTime x))‖ ≤
      (Module.finrank ℂ H * M) * orderEnvelope C 0 n x := by
  rw [LinearMap.trace_eq_sum_inner _ ρ.basis]
  refine (norm_sum_le _ _).trans ?_
  have he : ∀ j, ‖⟪ρ.basis j,(marked ρ x A * U (firstTime x)) (ρ.basis j)⟫_ℂ‖ ≤
      M * orderEnvelope C 0 n x := by
    intro j
    apply (norm_inner_le_norm _ _).trans
    rw [ρ.basis.norm_eq_one,one_mul,mul_apply_eq_comp,mul_comm]
    exact (ho.marked_bound hρ hc h _).trans
      (mul_le_mul (ho.power_le hc)
        (hu _ (Ioc_subset_Icc_self ho.firstTime_mem) j) (norm_nonneg _) (orderEnvelope_nonneg hc _ _ _))
  exact (Finset.sum_le_sum (fun j _ => he j)).trans_eq (by simp [mul_assoc])

variable [FiniteDimensional ℂ H] [Fintype κ] {c : Profile κ}

def fieldRadius (X : κ → H →ₗ[ℂ] H) (R : ℝ) :=
  ∑ a, R * ‖(X a).toContinuousLinearMap‖

theorem fieldRadius_nonneg (X : κ → H →ₗ[ℂ] H) (hr : 0 ≤ R) :
    0 ≤ fieldRadius X R := Finset.sum_nonneg (fun _ _ => mul_nonneg hr (norm_nonneg _))

theorem BoundedField.source_norm (h : BoundedField c R) (X : κ → H →ₗ[ℂ] H) (s : ℝ) (v : H) :
    ‖sourceMap X c s v‖ ≤ fieldRadius X R * ‖v‖ := by
  rw [sourceMap,LinearMap.sum_apply,fieldRadius,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [LinearMap.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul (h.bound s j) ((X j).toContinuousLinearMap.le_opNorm v)
    (norm_nonneg _) h.nonneg

theorem BoundedField.residual_norm (h : BoundedField c R) (X : κ → H →ₗ[ℂ] H)
    (hρ : ρ.Faithful) (hm : 0 ≤ M) (hu : PathBound ρ U M) (x : Angles n) :
    ‖residual ρ (sourceMap X c) U n x‖ ≤
      (Module.finrank ℂ H * M) * orderEnvelope (fieldRadius X R) 0 n x := by
  rw [residual]
  have hc := fieldRadius_nonneg X h.nonneg
  split
  · rename_i ho
    exact ho.marked_trace_bound hρ hc (fun _ => h.source_norm X _) hu
  rw [norm_zero]
  exact mul_nonneg (by positivity) (orderEnvelope_nonneg hc _ _ _)

end Quench.Protocol
end
