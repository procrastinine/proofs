module

public import Quench.Three.Contour.Atoms
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.DiscreteSubset

/-!
# Extracting all zeros on a bounded rectangular domain

The argument divides by the exact local order at one zero at a
time. After the last division the remaining factor has a global
logarithm. Compactness of a larger region ensures finiteness.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set

variable {U V : Set ℂ} {f : ℂ → ℂ} {a z : ℂ}

theorem finite_zeros (h : AnalyticOnNhd ℂ f V) (hc : IsPreconnected V) (hk : IsCompact V)
    (hz : z ∈ V) (hne : f z ≠ 0) : {w ∈ V | f w = 0}.Finite := by
  have hp := (h.eqOn_zero_or_eventually_ne_zero_of_preconnected hc).resolve_left
    (fun he => hne (he hz))
  have hf := hk.finite_sdiff_of_mem_codiscreteWithin
    (show {w | f w ≠ 0} ∈ codiscreteWithin V from hp)
  exact hf.subset (fun _ hw => ⟨hw.1,fun hn => hn hw.2⟩)

theorem isolate (hf : AnalyticOnNhd ℂ f U) (hc : IsPreconnected U)
    (hz : z ∈ U) (hne : f z ≠ 0) (ha : a ∈ U) :
    ∃ (n : ℕ) (g : ℂ → ℂ), AnalyticOnNhd ℂ g U ∧ g a ≠ 0 ∧
      ∀ w, f w = (w-a)^n*g w := by
  have he : ¬∀ᶠ w in 𝓝 a, f w = 0 := fun h =>
    hne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc ha h hz)
  obtain ⟨n,u,hu,h₀,h₁⟩ := (hf _ ha).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr he
  let g := fun w => if w=a then u a else f w/(w-a)^n
  refine ⟨n,g,?_,by simpa [g] using h₀,?_⟩
  · intro w hw
    by_cases h : w = a
    · subst w
      refine hu.congr ?_
      filter_upwards [h₁] with w he
      unfold g
      split
      · subst w; rfl
      next hw =>
        rw [he,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw))]
    refine ((hf _ hw).div ((analyticAt_id.sub analyticAt_const).pow n)
      (pow_ne_zero _ (sub_ne_zero.mpr h))).congr ?_
    filter_upwards [eventually_ne_nhds h] with y hy
    exact (ite_eq_right hy).symm
  intro w
  unfold g
  split
  · subst w
    exact h₁.self_of_nhds
  next hw => exact (mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw))).symm

theorem factors_of_finite (hU : Rectangular U) (hz : z ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hne : f z ≠ 0) (hfin : {w ∈ U | f w = 0}.Finite) :
    Nonempty (Factors U f) := by
  classical
  suffices H : ∀ (s : Finset ℂ) (g : ℂ → ℂ), AnalyticOnNhd ℂ g U → g z ≠ 0 →
      (∀ w ∈ U, g w = 0 → w ∈ s) → Nonempty (Factors U g) from
    H hfin.toFinset f hf hne (fun w hw he => hfin.mem_toFinset.mpr ⟨hw,he⟩)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg _ h
    obtain ⟨u,hu,he⟩ := hU.logarithm hg.differentiableOn
      (fun w hw h₀ => notMem_empty _ (h w hw h₀))
    exact ⟨⟨Unit,inferInstance,fun _ => .unit u hu,fun w hw => by simpa [Atom.value] using he w hw⟩⟩
  | @insert a s ha ih =>
    intro g hg hg₀ h
    by_cases ha₀ : a ∈ U
    · obtain ⟨n,u,hu,hu₀,he⟩ := isolate hg hU.convex.isPreconnected hz hg₀ ha₀
      have hu' : u z ≠ 0 := fun h => hg₀ (by rw [he,h,mul_zero])
      obtain ⟨F⟩ := ih u hu hu' (by
        intro w hw hw₀
        have hm := mem_insert.mp (h w hw (by rw [he,hw₀,mul_zero]))
        exact hm.resolve_left (by intro eq; subst w; contradiction))
      refine ⟨⟨Fin n ⊕ F.index,inferInstance,Sum.elim (fun _ => .root a ha₀) F.entry,?_⟩⟩
      intro w hw
      rw [Fintype.prod_sum_type]
      change (∏ _i : Fin n, (w-a)) * (∏ i, (F.entry i).value w) = _
      simp [F.eq _ hw,he]
    exact ih g hg hg₀ fun w hw he =>
      (mem_insert.mp (h w hw he)).resolve_left (fun h => ha₀ (h ▸ hw))

end Quench.Potts.Contour
end
