module

public import Mbl.Heisenberg.Collar.Symmetry
public import Mbl.Heisenberg.Collar.Measurable
public import Mbl.Heisenberg.Rotation.Probability

/-!
# Local measurability of the interaction formulas

For a fixed cut, every expression at zero displacement is measurable
with respect to the fields on its sites. We use the formulas also
outside the clean domain before multiplying by its indicator.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

open MeasureTheory Mbl.Probability.Front Mbl.Intervals

variable {S Λ Γ : Finset ℤ} (u : ℝ)

lemma measurable_domain (c : Cut) : MeasurableSet[localSpace field c.sites] (c.domain u) := by
  let _ : MeasurableSpace Sample := localSpace field c.sites
  simp only [Cut.domain,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (clean_measurable _ _ _)
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
  have hm : Measurable (fun ω : Sample => ω i) := by
    intro A hA
    exact site_le_local (σ := field) (s := (c.sites : Set ℤ)) (i := i) hi _ ⟨A,hA,rfl⟩
  exact measurableSet_le (continuous_abs.measurable.comp hm) measurable_const

lemma measurable_embed {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Op Λ}
    (k : Λ ⊆ Γ) (h : Measurable A) : Measurable (fun ω => embed k (A ω)) :=
  (embed k).toAlgHom.toLinearMap.toContinuousLinearMap.continuous.measurable.comp h

lemma measurable_energy (h : Λ ⊆ S) :
    Measurable[localSpace field S] (fun ω : Sample => energy Λ 1 ω) := by
  let _ : MeasurableSpace Sample := localSpace field S
  exact Measurable.of_eval fun s =>
    (local_energy_measurable Λ 1 s).mono (localSpace_mono h) le_rfl

lemma measurable_field (h : Λ ⊆ S) :
    Measurable[localSpace field S] (fun ω : Sample => fieldOp Λ ω) := by
  let _ : MeasurableSpace Sample := localSpace field S
  refine Matrix.measurable_iff.mpr fun i j => ?_
  by_cases hij : i = j
  · subst j
    simp only [fieldOp,realDiag,diagonal_apply_eq]
    exact Complex.measurable_ofReal.comp ((measurable_pi_apply i).comp (measurable_energy h))
  · simp only [fieldOp,realDiag,diagonal_apply_ne _ hij]
    exact measurable_const

lemma measurable_perturb (Λ S : Finset ℤ) :
    Measurable[localSpace field S]
      (fun ω => (origin u ω).perturb Λ (physical 0)) := by
  let _ : MeasurableSpace Sample := localSpace field S
  exact measurable_const (a := (origin u 0).perturb Λ (physical 0))

lemma measurable_forward (h : Λ ⊆ S) :
    Measurable[localSpace field S]
      (fun ω => (origin u ω).forward Λ (physical 0)) := by
  let _ : MeasurableSpace Sample := localSpace field S
  exact measurable_columns (measurable_energy h) (measurable_perturb u Λ S)

lemma measurable_backward (h : Λ ⊆ S) :
    Measurable[localSpace field S]
      (fun ω => (origin u ω).backward Λ (physical 0)) := by
  let _ : MeasurableSpace Sample := localSpace field S
  exact measurable_rows (measurable_energy h) (measurable_perturb u Λ S)

lemma measurable_correction (h : Λ ⊆ S) :
    Measurable[localSpace field S]
      (fun ω => (origin u ω).correction Λ (physical 0)) := by
  let _ : MeasurableSpace Sample := localSpace field S
  simp only [Base.correction,bare_origin]
  exact (((measurable_backward u h).mul
    ((measurable_field h).add (measurable_perturb u Λ S))).mul
      (measurable_forward u h)).sub (measurable_field h)

lemma measurable_boundary (h : Λ ⊆ S) (k : Λ ⊆ Γ) (i : ℤ) :
    Measurable[localSpace field S]
      (fun ω => (origin u ω).boundary k i (physical 0)) := by
  let _ : MeasurableSpace Sample := localSpace field S
  exact ((measurable_embed k (measurable_backward u h)).mul
    (measurable_const (a := (origin u 0).coeff (physical 0) i • exchange Γ i))).mul
      (measurable_embed k (measurable_forward u h))

lemma measurable_west (c : Cut) :
    Measurable[localSpace field c.sites]
      (fun ω => westPiece c (origin u ω) (physical 0)) := by
  let _ : MeasurableSpace Sample := localSpace field c.sites
  exact (measurable_embed c.westSites_west (measurable_correction u c.westSites_sub)).add
    (measurable_boundary u (c.leftWing_sub.trans c.westSites_sub) c.left_west c.a)

lemma measurable_east (c : Cut) :
    Measurable[localSpace field c.sites]
      (fun ω => eastPiece c (origin u ω) (physical 0)) := by
  let _ : MeasurableSpace Sample := localSpace field c.sites
  exact ((measurable_embed c.eastSites_east (measurable_correction u c.eastSites_sub)).sub
    (measurable_embed c.mid_east (measurable_correction u c.mid_sub))).add
      (measurable_boundary u (c.rightWing_sub.trans c.eastSites_sub) c.right_east c.lastSite)

lemma measurable_remainder (c : Cut) :
    Measurable[localSpace field c.sites]
      (fun ω => remainder c (origin u ω) (physical 0)) := by
  let _ : MeasurableSpace Sample := localSpace field c.sites
  have hs : c.sites ⊆ c.sites := Subset.rfl
  have hc : Measurable (fun ω => cross c (origin u ω) (physical 0)) :=
    ((measurable_embed c.sites_sub (measurable_correction u hs)).sub
      (measurable_embed c.west_strip (measurable_correction u c.westSites_sub))).sub
      ((measurable_embed c.east_strip (measurable_correction u c.eastSites_sub)).sub
        (measurable_embed c.mid_strip (measurable_correction u c.mid_sub)))
  have hl : Measurable (fun ω => fromLeft c (origin u ω) (physical 0)) :=
    (measurable_boundary u hs c.sites_sub c.a).sub
      (measurable_boundary u (c.leftWing_sub.trans c.westSites_sub) c.left_strip c.a)
  have hr : Measurable (fun ω => fromRight c (origin u ω) (physical 0)) :=
    (measurable_boundary u hs c.sites_sub c.lastSite).sub
      (measurable_boundary u (c.rightWing_sub.trans c.eastSites_sub) c.right_strip c.lastSite)
  exact (hc.add hl).add hr

end Mbl.Heisenberg.Collar
