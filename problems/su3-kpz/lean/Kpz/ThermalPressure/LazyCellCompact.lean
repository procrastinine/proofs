import Kpz.ThermalPressure.LazyCellCentral
import Kpz.Profile.ScatterInvariant

/-!
# Compactness of grouped gates with a prescribed singleton gap
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

open Kpz.Yangian Kpz.Rows Kpz.Rows.Gate Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian.Cells

variable {d m j : ℕ} [NeZero d] {R : Gate α d}

local notation "C" => Kpz.ThermalCurrent.Quadratic.singleton


/-- A matrix coordinate on gates, used to take compact limits. -/
def asUnitGate (M : unitaryGroup (α × Fin d) ℂ) : Gate α d := ⟨M.1,M.2.1,M.2.2⟩

abbrev Space (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) :=
  unitaryGroup (α × Fin d) ℂ × Matrix α α ℂ

omit [Nonempty α] [NeZero d] in
lemma continuous_coordinate :
    Continuous (fun x : Space α d => (asUnitGate x.1).R) :=
  continuous_subtype_val.comp continuous_fst

omit [Nonempty α] [NeZero d] in
lemma continuous_orbit (m : ℕ) :
    Continuous (fun x : Space α d => (C (asUnitGate x.1) ^ m) x.2) := by
  induction m with
  | zero => simpa only [pow_zero,one_apply_eq_self] using
      (continuous_snd (X:=unitaryGroup (α × Fin d) ℂ) (Y:=Matrix α α ℂ))
  | succ k ih =>
    simp_rw [_root_.pow_succ',mul_apply_eq_comp,singleton_formula]
    have h := continuous_coordinate (α:=α) (d:=d)
    exact trRL.continuous_of_finiteDimensional.comp
      ((h.matrix_conjTranspose.mul
        ((auxHom α (Fin d)).toLinearMap.continuous_of_finiteDimensional.comp ih)).mul h)

lemma continuous_size (m : ℕ) [NeZero m] :
    Continuous (fun x : Space α d => size (cellGate (asUnitGate x.1) m) x.2) := by
  have h : Continuous (fun Y : Matrix α α ℂ => hn Y) :=
    hsEquiv.toLinearMap.continuous_of_finiteDimensional.norm
  have hw := continuous_orbit (α:=α) (d:=d) m
  have ht : Continuous (fun x : Space α d => size (cellGate (asUnitGate x.1) m) x.2 ^ 2) := by
    simp_rw [cell_size_sq]
    exact ((h.comp (hw.sub continuous_snd)).pow 2).add
      (((h.comp continuous_snd).pow 2).sub ((h.comp hw).pow 2))
  simpa only [Real.sqrt_sq size_nonneg] using ht.sqrt

variable (S : Tensor α d) (U : ℝ)

def admissible (S : Tensor α d) (U : ℝ) : Set (Space α d) :=
  {x | (∀ i, Commute (asUnitGate x.1).R
    (auxHom α (Fin d) (spins S i) + siteHom α (Fin d) (spins (definingSite d) i))) ∧
    AdjointGap (asUnitGate x.1) (spins S) U ∧
    laplace S x.2 = ((2*(d:ℝ):ℝ):ℂ) • x.2 ∧ hn x.2 = 1}

lemma admissible_compact : IsCompact (admissible S U) := by
  let : CompactSpace (unitaryGroup (α × Fin d) ℂ) := compact_unitary
  have hM := continuous_coordinate (α:=α) (d:=d)
  have hh {ι : Type} [Fintype ι] [DecidableEq ι] : Continuous (fun Y : Matrix ι ι ℂ => hn Y) :=
    hsEquiv.toLinearMap.continuous_of_finiteDimensional.norm
  refine (isCompact_univ.prod (isCompact_closedBall (0 : Matrix α α ℂ) 1)).of_isClosed_subset
    ?_ (fun x hx => ?_)
  · rw [admissible,Set.ofPred_and,Set.ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_eq (hM.mul continuous_const)
      (continuous_const.mul hM)).inter ?_
    rw [Set.ofPred_and]
    refine IsClosed.inter ?_ ?_
    · simp only [AdjointGap,Set.ofPred_forall]
      refine isClosed_iInter fun F => isClosed_iInter fun hf =>
        isClosed_iInter fun X => isClosed_iInter fun hx =>
          isClosed_le continuous_const (continuous_const.mul ?_)
      exact (hh.comp (((hM.matrix_conjTranspose.mul continuous_const).mul hM).sub
        continuous_const)).div_const _
    rw [Set.ofPred_and]
    have hx : Continuous (fun x : Space α d => x.2) := continuous_snd
    exact (isClosed_eq ((laplace S).continuous_of_finiteDimensional.comp hx)
      ((continuous_const (y:=((2*(d:ℝ):ℝ):ℂ))).smul hx)).inter
        (isClosed_eq (hh.comp hx) continuous_const)
  · refine ⟨Set.mem_univ _,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Kpz.Profile.Scatter.operator_le_hn _).trans_eq hx.2.2.2

lemma admissible_positive (hu : 0 ≤ U) (m : ℕ) [NeZero m] :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ admissible S U,
      b ≤ size (cellGate (asUnitGate x.1) m) x.2 := by
  by_cases hs : (admissible S U).Nonempty
  · obtain ⟨x,hx,hm⟩ := (admissible_compact S U).exists_isMinOn hs
      (continuous_size m).continuousOn
    refine ⟨size (cellGate (asUnitGate x.1) m) x.2,lt_of_le_of_ne size_nonneg ?_,fun y hy => hm hy⟩
    intro he
    have hz := cell_kernel hx.1 hx.2.1 hu he.symm hx.2.2.1
    have hnz := hx.2.2.2
    simp [hz,hn] at hnz
  exact ⟨1,zero_lt_one,fun x hx => False.elim (hs ⟨x,hx⟩)⟩

omit [NeZero d] [Nonempty α] in
lemma size_smul (R : Gate α d) (z : ℂ) (X : Matrix α α ℂ) :
    size R (z • X) = ‖z‖ * size R X := by
  change hn (defectMap R (z • X)) / Real.sqrt d = ‖z‖ * (hn (defectMap R X) / Real.sqrt d)
  rw [map_smul,hn_smul,mul_div_assoc]

/-- Compact sets of equivariant singletons with a uniform adjoint gap
retain such a gap after grouping any fixed number of sites. -/
theorem compact_gap (hb : Brackets S S) (ht : trace S = 0)
    (hu : 0 ≤ U) (m : ℕ) [NeZero m] :
    ∃ K : ℝ, 0 < K ∧ ∀ R : Gate α d,
      (∀ i, Commute R.R (auxHom α (Fin d) (spins S i) +
        siteHom α (Fin d) (spins (definingSite d) i))) →
      AdjointGap R (spins S) U → AdjointGap (cellGate R m) (spins S) K := by
  obtain ⟨b,hb',hb₀⟩ := admissible_positive S U hu m
  refine ⟨b⁻¹,by positivity,?_⟩
  intro R hR hg F hF X hX
  rw [size_factor,normalizedHS,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rcases (hn_nonneg (F X)).eq_or_lt with he | he
  · rw [← he]
    exact mul_nonneg (by positivity) size_nonneg
  let z := (hn (F X) : ℂ)⁻¹
  have hz : ‖z‖ = (hn (F X))⁻¹ := by simp [z,abs_of_pos he]
  let x : Space α d := (⟨R.R,R.unit_left,R.unit_right⟩,z • F X)
  have hrev : asUnitGate x.1 = R := rfl
  have hx : x ∈ admissible S U := by
    unfold admissible
    simp only [Set.mem_ofPred_eq]
    rw [hrev]
    refine ⟨hR,hg,?_,?_⟩
    · change laplace S (z • F X) = ((2*(d:ℝ):ℝ):ℂ) • (z • F X)
      rw [map_smul,spin_laplace hb ht F hF hX,smul_comm]
    change hn (z • F X) = 1
    rw [hn_smul,hz,inv_mul_cancel₀ he.ne']
  have hs := hb₀ x hx
  rw [hrev] at hs
  change b ≤ size (cellGate R m) (z • F X) at hs
  rw [size_smul,hz,le_inv_mul_iff₀ he,mul_comm] at hs
  rwa [le_inv_mul_iff₀ hb']


end OddCell

end Kpz.ThermalPressure.HalfLine
