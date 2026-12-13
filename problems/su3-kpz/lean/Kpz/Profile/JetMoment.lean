import Kpz.Profile.JetTest

/-!
# From local tests to the two phase bounds

The current on a width edge is defined by integration over all real
rapidities. Here we only need an estimate of its difference between
adjacent edges. The number of contributing widths is linear in the
scale, independently of the choice of smooth mask.
-/

noncomputable section

open Real Filter Set MeasureTheory ProbabilityTheory Matrix
open Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
namespace Kpz.Profile.Cut

open Kpz.LaxFamily Scatter.Cell

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {Ω : Type*} [MeasurableSpace Ω]
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {C : Cutoff} {B M N k : ℝ}

namespace Jet

variable {L : ℝ}

def factor (j : Fin 2) (x : ℝ) := if j = 0 then x else 1

lemma factor_pos (j : Fin 2) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ factor j x := by
  unfold factor
  split <;> simp_all

omit [NeZero d] in
lemma total (C : Cutoff) (hm : 4 ≤ M) (hmn : M ≤ N) (hl : 1 ≤ L)
    (k : ℝ) (j : Fin 2) (t : ℝ) (p : Response d)
    (h : ∀ m : ℕ, (m:ℝ)+1 ≤ 3*N →
      |source t m - divergence (p.flux j) m| ≤
        L * Dk k^2 * factor j (m+1) * log (2*N)^7 + L * N^(-124:ℝ)) :
    |t - ∑ m ∈ Finset.range ⌊3*M⌋₊, mask C M m * divergence (p.flux j) m| ≤
    9*L * Dk k^2 * (M * factor j M) * log (2*N)^7 + 9*L * N^(-123:ℝ) := by
  have hm' := positive_scale hm
  have hn : 0 < N := by linarith
  have hl' : 0 < L := by linarith
  have hg : 0 ≤ log (2*N) := Real.log_nonneg (by linarith)
  have hf := factor_pos j hm'.le
  have hp : N * N^(-124:ℝ) = N^(-123:ℝ) := by
    nth_rw 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hn]
    norm_num
  let b := L * Dk k^2 * (3 * factor j M) * log (2*N)^7 + L * N^(-124:ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  have hs := Nat.floor_le (show 0 ≤ 3*M by positivity)
  rw [← source_sum C hm t, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _m ∈ Finset.range ⌊3*M⌋₊, b := by
      apply Finset.sum_le_sum
      intro m hmem
      have hml : (m:ℝ)+1 ≤ 3*M :=
        (by exact_mod_cast Finset.mem_range.mp hmem : (m:ℝ)+1 ≤ (⌊3*M⌋₊:ℝ)).trans hs
      rw [← mul_sub, abs_mul, abs_of_nonneg (mask_range C M m).1]
      apply (mul_le_of_le_one_left (abs_nonneg _) (mask_range C M m).2).trans
      apply (h m (by linarith)).trans
      have hfac : factor j (m+1) ≤ 3 * factor j M := by
        unfold factor
        split <;> linarith
      unfold b
      gcongr
    _ ≤ 3*M*b := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs hb
    _ = 9*L * Dk k^2 * (M * factor j M) * log (2*N)^7 +
        (3*M*L)*N^(-124:ℝ) := by unfold b; ring
    _ ≤ 9*L * Dk k^2 * (M * factor j M) * log (2*N)^7 +
        (9*N*L)*N^(-124:ℝ) := by gcongr; linarith
    _ = _ := by rw [← hp]; ring

end Jet

namespace JointRows

open Jet

variable (J : JointRows hS q Q κ)

def observable (j : Fin 2) (k : ℝ) (z : Ω) :=
  if j = 0 then -k else J.ω (k,z)

def testedSource (j : Fin 2) (k : ℝ) (Z : Test Ω) :=
  ∫ z, Z.z z * J.observable j k z ∂κ k

/-- A bound on the local discrepancy with a test shared by the rows.
There is no macroscopic cutoff in this assertion. -/
def LocalEstimate (L N k : ℝ) : Prop :=
  ∀ (j : Fin 2) (Z : Test Ω) (m : ℕ), (m:ℝ)+1 ≤ 3*N →
    |source (J.testedSource j k Z) m - divergence ((J.response k Z).flux j) m| ≤
      L * Dk k^2 * factor j (m+1) * log (2*N)^7 + L * N^(-124:ℝ)

variable {J} {L : ℝ}

theorem LocalEstimate.error (he : J.LocalEstimate L N k)
    (hr : J.Regular k) (hb : UniformBounds C d B)
    (hl : 1 ≤ L) (hm : 4 ≤ M) (hmn : M ≤ N) (j : Fin 2) :
    (∫ z, |J.observable j k z - J.band C j M (k,z)| ∂κ k) ≤
      9*L * Dk k^2 * (M * factor j M) * log (2*N)^7 + 9*L * N^(-123:ℝ) := by
  have hi : Integrable (J.observable j k) (κ k) := by
    unfold observable
    by_cases h : j = 0
    · simp only [h, ite_true]; exact integrable_const _
    · simp only [ite_eq_right h]; exact hr.2.2
  have ho : Measurable (J.observable j k) := by
    unfold observable
    by_cases h : j = 0
    · simp only [h, ite_true]; exact measurable_const
    · simp only [ite_eq_right h]; exact J.frequency.comp measurable_prodMk_left
  let f := fun z => J.observable j k z - J.band C j M (k,z)
  have hf : Measurable f := ho.sub ((J.measurable_band C j M).comp measurable_prodMk_left)
  let Z := signTest hf
  have hlaw :
      (∫ z, |f z| ∂κ k) = J.testedSource j k Z -
      ∑ m ∈ Finset.range ⌊3*M⌋₊, mask C M m * divergence ((J.response k Z).flux j) m := by
    rw [← J.band_flux hb hm j k Z, testedSource,
      ← integral_sub (Z.integrable hi) (Z.integrable (J.band_integrable hb hm j k))]
    apply integral_congr_ae
    filter_upwards with z
    exact (signTest_mul hf z).symm.trans (mul_sub _ _ _)
  rw [show (∫ z, |J.observable j k z - J.band C j M (k,z)| ∂κ k) = _ from hlaw]
  exact (le_abs_self _).trans
    (total C hm hmn hl k j _ (J.response k Z) (he j Z))

theorem LocalEstimate.derivative (he : J.LocalEstimate L N k)
    (hr : J.Regular k) (hb : UniformBounds C d B)
    (hl : 1 ≤ L) (hm : 4 ≤ M) (hmn : M ≤ N) :
    J.Derivative C (9*L) M N k := by
  constructor
  · simpa only [observable, factor, ite_true, sq M] using he.error hr hb hl hm hmn 0
  · simpa only [observable, factor, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      mul_one] using he.error hr hb hl hm hmn 1

theorem derivative_of_local (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hl : 1 ≤ L) (he : ∀ᶠ N : ℝ in atTop, ∀ᵐ k ∂brillouin,
      |k| ≤ N^(-2+1/10:ℝ) → J.LocalEstimate L N k) (C : Cutoff) :
    J.DerivativeEstimate C := by
  obtain ⟨B,hb⟩ := uniform_bounds C (NeZero.one_le : 1 ≤ d)
  refine ⟨9*L, by linarith, ?_⟩
  filter_upwards [he] with N hN
  intro M hm hmn
  filter_upwards [hN,J.regular_ae hh ht hq] with k hk hr
  exact fun h => (hk h).derivative hr hb hl hm hmn

end JointRows
end Kpz.Profile.Cut
