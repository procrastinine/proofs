module

public import Kpz.Profile.WaveSquareGrid
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Mixed moments determine a compact complex array

A product of closed disks is compact. The complex algebra generated
by its coordinates and their conjugates is dense in the continuous
functions, so agreement of mixed moments determines the law.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology ComplexConjugate Pointwise

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {ι : Type} {m : ℕ}

def monomial (s : Fin m → Bool) (i : Fin m → ι) (x : ι → UnitDisk) : ℂ :=
  ∏ k, if s k then conj (x (i k) : ℂ) else (x (i k) : ℂ)

lemma continuous_monomial (s : Fin m → Bool) (i : Fin m → ι) :
    Continuous (monomial s i) := by
  apply continuous_finsetProd
  intro k _
  by_cases he : s k = true
  · simp only [he,ite_true]
    exact ((continuous_apply _).subtype_val).star
  · simp only [he]
    exact (continuous_apply _).subtype_val

private def index (i : ι) : C(ι → UnitDisk,ℂ) :=
  ⟨fun x => (x i : ℂ), (continuous_apply i).subtype_val⟩

private lemma product {f : C(ι → UnitDisk,ℂ)}
    (hf : f ∈ Submonoid.closure (range index ∪ star (range index))) :
    ∃ m : ℕ, ∃ (s : Fin m → Bool) (i : Fin m → ι), ∀ x, f x = monomial s i x := by
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with ⟨i,rfl⟩ | hf
    · exact ⟨1,fun _ => false,fun _ => i,fun x => by simp [index,monomial]⟩
    obtain ⟨i,hi⟩ := Set.mem_star.mp hf
    have he : f = star (index i) := by rw [hi,star_star]
    exact ⟨1,fun _ => true,fun _ => i,fun x => by simp [he,index,monomial]⟩
  | one => exact ⟨0,Fin.elim0,Fin.elim0,fun x => by simp [monomial]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨m,s,i,hf⟩ := hf
    obtain ⟨n,t,j,hg⟩ := hg
    refine ⟨m+n,Fin.append s t,Fin.append i j,?_⟩
    intro x
    simp only [ContinuousMap.mul_apply,hf,hg,monomial]
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]

private lemma dense : closure
      ((StarAlgebra.adjoin ℂ (range (index (ι := ι)))) : Set C(ι → UnitDisk,ℂ)) = univ := by
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints]
  · rfl
  · intro x y h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨index i,⟨index i,StarAlgebra.subset_adjoin ℂ _ (mem_range_self _),rfl⟩,
      fun he => hi (Subtype.ext he)⟩

variable [Countable ι]

private lemma finite_integral (μ : Measure (ι → UnitDisk)) [IsProbabilityMeasure μ]
    (f : C(ι → UnitDisk,ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_continuous (μ : Measure (ι → UnitDisk)) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(ι → UnitDisk,ℂ) => ∫ x, f x ∂μ) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [dist_eq_norm,dist_eq_norm,← integral_sub (finite_integral μ f) (finite_integral μ g)]
  simpa [probReal_univ] using
    norm_integral_le_of_norm_le_const (μ := μ) (.of_forall (f-g).norm_coe_le_norm)

theorem law_of_moments {μ ν : Measure (ι → UnitDisk)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ m : ℕ, ∀ (s : Fin m → Bool) (i : Fin m → ι),
      (∫ x, monomial s i x ∂μ) = ∫ x, monomial s i x ∂ν) : μ = ν := by
  let E := {f : C(ι → UnitDisk,ℂ) | (∫ x, f x ∂μ) = ∫ x, f x ∂ν}
  have he : IsClosed E := isClosed_eq (integral_continuous μ) (integral_continuous ν)
  have ha : ((StarAlgebra.adjoin ℂ (range (index (ι := ι)))) : Set C(ι → UnitDisk,ℂ)) ⊆ E := by
    intro f hf
    change f ∈ (StarAlgebra.adjoin ℂ (range index)).toSubalgebra.toSubmodule at hf
    rw [StarAlgebra.adjoin_eq_span] at hf
    change (∫ x, f x ∂μ) = ∫ x, f x ∂ν
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨m,s,i,he⟩ := product hf
      simp_rw [he]
      exact h m s i
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.add_apply,integral_add (finite_integral μ f) (finite_integral μ g),
        integral_add (finite_integral ν f) (finite_integral ν g),hf,hg]
    | smul a f _ hf => simp only [ContinuousMap.smul_apply,integral_smul,hf]
  have hall := closure_minimal ha he
  rw [dense] at hall
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : C(ι → UnitDisk,ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hf : (∫ x, (f x : ℂ) ∂μ) = ∫ x, (f x : ℂ) ∂ν := hall (mem_univ F)
  rw [integral_complex_ofReal,integral_complex_ofReal] at hf
  exact Complex.ofReal_injective hf

end Kpz.Profile.UniformColour.Certificate.Square.Disk
