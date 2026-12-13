module

public import Quench.Potts.Marks.Residual
public import Quench.Three.Spin.WindowPower
public import Quench.Three.Characters.Thermal

/-!
# Testing the microscopic level counts with general weights

Pointwise convergence along each energy and momentum window combines
with one common Boltzmann bound. The test and the circumference may
both vary. This form accommodates twists and energy moments.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Spectral
open scoped Classical Real

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {n : ℕ}
    {S : ∀ i, RowSpectrum Colour (N i)}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {K A : ℝ} {a : Label}

theorem window_fibres (hn : Tendsto N l atTop) (S : ∀ i, RowSpectrum Colour (N i))
    (a : Label) :
    Tendsto (fun p : Fibres (fun i => window (S i) a) =>
      ((S p.1).scaled normalization p.2.val,
        (N p.1:ℝ) * ((S p.1).line p.2.val).momentum))
      (fibres l (fun i => window (S i) a)) (𝓝 (a.rate,a.momentum)) := by
  have hf := fibres_fst l (fun i => window (S i) a)
  refine Tendsto.prodMk_nhds ?_ ?_
  · let s := fun i => window (S i) a
    let T := fun p : Fibres s => S p.1
    let x := fun p : Fibres s => p.2.val
    exact Magnetic.window_rate (S := T) (x := x) (a := a) (hn.comp hf) (fun p => p.2.property)
  exact tendsto_const_nhds.congr (fun p =>
    ((mem_window _ _ _).mp p.2.property).2.symm)

omit [CompleteSpace E] in
theorem weighted_window (hn : Tendsto N l atTop)
    (g : ∀ i, (Fin (N i) → Colour) → E) {b : E}
    (hm : Tendsto (fun p : Fibres (fun i => window (S i) a) => g p.1 p.2.val)
      (fibres l (fun i => window (S i) a)) (𝓝 b)) :
    Tendsto (fun i => ∑ j ∈ window (S i) a, g i j) l (𝓝 (count a • b)) := by
  have h : Tendsto (fun i => ∑ _ ∈ window (S i) a, (1:ℝ)) l (𝓝 (count a:ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [agrees_count S hn a] with i hi
    rw [sum_const,nsmul_eq_mul,mul_one,← multiplicity,hi]
  simpa only [one_smul,Nat.cast_smul_eq_nsmul] using
    fibres_limit (fun _ _ => 1) g (.of_forall fun _ _ _ => zero_le_one) h hm

theorem thermal_residual (hA : 0 < A) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset Label, ∀ᶠ n : ℕ in atTop, ∀ S : RowSpectrum Colour n,
      ∑ j ∈ (F.biUnion (window S))ᶜ, term S A 0 j ≤ ε := by
  obtain ⟨F,hF⟩ := mass_upper hA (w := 0) (by norm_num) hε
  refine ⟨F,?_⟩
  filter_upwards [hF] with n hn
  intro S
  specialize hn S
  rw [oblique_sum,← sum_add_sum_compl (F.biUnion (window S))] at hn
  unfold mass at hn
  rw [← sum_biUnion (disjoint_windows S (F : Set Label)),add_le_add_iff_left] at hn
  exact hn

theorem tested_spectrum [l.NeBot] (hn : Tendsto N l atTop)
    (g : ∀ i, (Fin (N i) → Colour) → E) (b : Label → E)
    (hA : 0 < A) (hK : 0 < K)
    (hb : ∀ᶠ i in l, ∀ j, ‖g i j‖ ≤ K * Real.exp (-A * (S i).scaled normalization j))
    (hm : ∀ a : Label, Tendsto (fun p : Fibres (fun i => window (S i) a) => g p.1 p.2.val)
      (fibres l (fun i => window (S i) a)) (𝓝 (b a))) :
    Summable (fun a => count a • b a) ∧
      Tendsto (fun i => ∑ j, g i j) l (𝓝 (∑' a, count a • b a)) := by
  have hg : ∀ᶠ i in l, ∀ j, ‖g i j‖ ≤ K * term (S i) A 0 j := by
    simpa only [term,mul_zero,Real.cosh_zero,Real.sinh_zero,one_mul,zero_mul,add_zero] using hb
  refine sum_of_phased_windows (s := fun i => window (S i))
    (fun i => disjoint_windows _ _) (fun a => weighted_window hn g (hm a)) ?_ ?_
  · obtain ⟨U,_,hu⟩ := calibrated.oblique_upper bounded_heat hA
    refine ⟨K*U,?_⟩
    filter_upwards [hg,hn.eventually (eventually_gt_atTop 0)] with i hi hn'
    refine (sum_le_sum (fun j _ => hi j)).trans ?_
    rw [← mul_sum,← oblique_sum]
    exact mul_le_mul_of_nonneg_left (hu _ hn' (S i) 0 (by norm_num)) hK.le
  intro ε hε
  obtain ⟨F,hF⟩ := thermal_residual hA (div_pos hε hK)
  refine ⟨F,?_⟩
  filter_upwards [hg,hn.eventually hF] with i hi h
  refine (sum_le_sum (fun j _ => hi j)).trans ?_
  rw [← mul_sum,mul_comm]
  exact (le_div_iff₀ hK).mp (h (S i))

end Quench.Potts.Three.Modular
end
