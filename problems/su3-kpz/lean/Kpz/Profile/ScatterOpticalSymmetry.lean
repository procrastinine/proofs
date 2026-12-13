import Kpz.Profile.SharpTransfer
import Kpz.Fibre.WardSym

/-!
# Reflection symmetry of the current spectrum near zero momentum

The Ward identity transfers reflection in frequency from the charge
law to the current law whenever the lattice dispersion is nonzero.
Weak continuity in momentum gives the same symmetry at zero.
-/

noncomputable section

open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace Kpz.Profile.Optical

open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport

variable {μ : Measure ℝ} {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

lemma symmetric_density (h : μ.map (fun x => -x) = μ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (he : ∀ x, f (-x) = f x) :
    (μ.withDensity f).map (fun x => -x) = μ.withDensity f := by
  ext S hs
  have hm : Measurable (fun x : ℝ => -x) := by fun_prop
  rw [Measure.map_apply hm hs,withDensity_apply _ (hm hs),withDensity_apply _ hs]
  have hu := setLIntegral_map (μ := μ) hs hf hm
  rw [h] at hu
  simpa only [he] using hu.symm

lemma symmetric_rescale (h : μ.map (fun x => -x) = μ) (v : ℝ) (c : ℝ≥0∞) :
    (c • μ.map (fun x => x/v)).map (fun x => -x) = c • μ.map (fun x => x/v) := by
  have hm : Measurable (fun x : ℝ => -x) := by fun_prop
  have hd : Measurable (fun x : ℝ => x/v) := by fun_prop
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm hd]
  have he : (fun x : ℝ => -x) ∘ (fun x : ℝ => x/v) =
      (fun x : ℝ => x/v) ∘ (fun x : ℝ => -x) := by funext x; simp [neg_div]
  rw [he,← Measure.map_map hd hm,h]

lemma symmetric_charFun (h : μ.map (fun x => -x) = μ) (t : ℝ) :
    charFun μ (-t) = charFun μ t := by
  have e : (fun x : ℝ => -x) = fun x => (-1:ℝ)*x := by funext; ring
  have h' := congrArg (fun m : Measure ℝ => charFun m t) h
  rwa [e,charFun_map_mul,neg_one_mul] at h'

lemma symmetric_of_charFun [IsFiniteMeasure μ] (h : ∀ t, charFun μ (-t) = charFun μ t) :
    μ.map (fun x => -x) = μ := by
  have e : (fun x : ℝ => -x) = fun x => (-1:ℝ)*x := by funext; ring
  apply Measure.ext_of_charFun
  funext t
  rw [e,charFun_map_mul,neg_one_mul,h]

lemma symmetric_current_of_dispersion (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {k : ℝ} (hk : 0 < Dk k) : (Ik q k).map (fun x => -x) = Ik q k := by
  have he := symmetric_density (Sk_symm hH h0 ht k)
    (f := fun x : ℝ => ENNReal.ofReal (x^2)) (by fun_prop) (fun x => by rw [neg_sq])
  rw [Sk_ward hH h0 ht,Measure.map_smul _ (by fun_prop)] at he
  ext S
  have h := congrArg (fun m : Measure ℝ => m S) he
  simp only [smul_apply,smul_eq_mul] at h
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    ENNReal.ofReal_ne_top).mp h

lemma current_charFun_continuous (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Continuous fun k => charFun (Ik q k) t := by
  simp only [charFun_Ik]
  exact (swapBond d).continuous_phi_k xv_mem_L0 xv_mem_L0.1 t

lemma symmetric_current_zero (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    (Ik q 0).map (fun x => -x) = Ik q 0 := by
  apply symmetric_of_charFun
  intro t
  have h (s : ℝ) : Tendsto (fun k => charFun (Ik q k) s) (𝓝[≠] 0)
      (𝓝 (charFun (Ik q 0) s)) :=
    (current_charFun_continuous q s).continuousAt.continuousWithinAt
  refine tendsto_nhds_unique ((h (-t)).congr' ?_) (h t)
  filter_upwards [eventually_Dk_pos] with k hk
  exact symmetric_charFun (symmetric_current_of_dispersion hH h0 ht hk) t

theorem symmetric_current (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∀ᶠ k in 𝓝 (0:ℝ), (Ik q k).map (fun x => -x) = Ik q k := by
  rw [← nhdsWithin_univ (0:ℝ),show (univ : Set ℝ) = {0}ᶜ ∪ {0} by simp,nhdsWithin_union]
  refine Filter.eventually_sup.mpr ⟨?_,?_⟩
  · exact eventually_Dk_pos.mono fun _ hk => symmetric_current_of_dispersion hH h0 ht hk
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [mem_singleton_iff.mp hk]
  exact symmetric_current_zero hH h0 ht

end Kpz.Profile.Optical
