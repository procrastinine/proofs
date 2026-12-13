import Kpz.Profile.ScatterGaugeOrdering

/-!
# A single separation bound for every change of origin

Compactness supplies a common inverse width and inverse rapidity gap.
The ambient microscopic scale may then be chosen arbitrarily large.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily
open scoped ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut Cut.Contact Cut.Contact.Scales Optical

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {N δ t Z H T : ℝ}

lemma uniform_inverse {f : ℝ → ℝ} (hc : Continuous f)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t) :
    ∀ᶠ B : ℝ in atTop, ∀ t ∈ Icc (0:ℝ) 1, 1 ≤ B * f t := by
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  filter_upwards [eventually_ge_atTop (1/f a)] with B hb t ht
  have hb' : 0 < B := lt_of_lt_of_le (one_div_pos.mpr (hp a ha)) hb
  exact ((div_le_iff₀ (hp a ha)).mp hb).trans
    (mul_le_mul_of_nonneg_left (hm ht) hb'.le)

lemma uniform_geometry {l : α → RowLabel}
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, (moved (l i) t).r ≤ 1)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (fun i => (moved (l i) t).v)) :
    ∀ᶠ B : ℝ in atTop, ∀ N : ℝ, B ≤ N → ∀ t ∈ Icc (0:ℝ) 1,
      Geometry (fun i => moved (l i) t) B N := by
  have hw (i : α) : ∀ᶠ B : ℝ in atTop, ∀ t ∈ Icc (0:ℝ) 1,
      1 ≤ B * (moved (l i) t).r :=
    uniform_inverse (moved_continuous_r _) (fun t _ => (moved (l i) t).positive)
  have hg (i j : α) : ∀ᶠ B : ℝ in atTop, ∀ t ∈ Icc (0:ℝ) 1, i ≠ j →
      1 ≤ B * |(moved (l j) t).v - (moved (l i) t).v| := by
    by_cases he : i = j
    · exact .of_forall fun _ _ _ h => False.elim (h he)
    have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 <
        |(moved (l j) t).v - (moved (l i) t).v| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun h => he ((hi t ht) h.symm)))
    filter_upwards [uniform_inverse
      ((moved_continuous_v _).sub (moved_continuous_v _)).abs hp] with B hb t ht _
    exact hb t ht
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr hw,
    eventually_all.mpr (fun i => eventually_all.mpr (hg i))] with B h₁ h₂ h₃ N hn t ht
  exact ⟨h₁,hn,hs t ht,fun i => h₂ i t ht,fun i j => h₃ i j t ht⟩

lemma band_injection (α : Type) [Fintype α] :
    ∃ v : α → ℝ, Function.Injective v ∧ ∀ i, v i ∈ Icc (1/16:ℝ) (1/8) := by
  let c := (Fintype.card α:ℝ)+1
  let k := Fintype.equivFin α
  have hc : 0 < c := by unfold c;positivity
  refine ⟨fun i => (1+((k i).val:ℝ)/c)/16,fun i j he => ?_,fun i => ?_⟩
  · apply k.injective
    apply Fin.ext
    have he' : ((k i).val:ℝ)/c = ((k j).val:ℝ)/c := by linarith only [he]
    exact_mod_cast (div_left_inj₀ hc.ne').mp he'
  have hl : 0 ≤ ((k i).val:ℝ)/c := by positivity
  have hu : ((k i).val:ℝ)/c ≤ 1 := by
    rw [div_le_one hc]
    have h : ((k i).val:ℝ) < Fintype.card α := by exact_mod_cast (k i).isLt
    unfold c
    linarith
  constructor <;> linarith

end Kpz.Profile.Gauge
