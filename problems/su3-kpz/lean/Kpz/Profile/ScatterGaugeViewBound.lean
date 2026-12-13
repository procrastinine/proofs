import Kpz.Profile.ScatterGaugeEnsemble
import Kpz.LaxFamily.PermCoherent

/-!
# Finite transfer estimates for the full matrix correlation

The comparison applies at every fixed parameter, with explicit
dependence on the total variations of the two tests. The same bound
also controls the relative matrix rotation.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory ProbabilityTheory Kpz.Rows.Gate Kpz.LaxFamily Kpz.Fibre Kpz.Transport
open scoped ComplexConjugate ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {ι : Type} [Fintype ι] [DecidableEq ι] {l : ι → RowLabel}
  {A B L M X Y C Z : List ι} {N R : ℝ}
open scoped Matrix.Norms.L2Operator

namespace View

variable {α β : Type} [Fintype α] [Fintype β]
  {u : α → ℝ} {v : β → ℝ} (F : α → View d l L) (G : β → View d l L)
  {K : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (K i)]
  (D : ∀ i, JointRows hS (S.V.T i) (probe S i) (K i)) (a : ι → Fin (d-1))

def tolerance (Q : Matrix (Fin d) (Fin d) ℂ) (m : ℕ) (R N : ℝ) :=
  2 * costConstant Q * (1 + (m:ℝ))^14 * R^15 * N^(-(1:ℝ)/6)

def spectralTable (F : α → View d l L) (G : β → View d l L)
    (a : ι → Fin (d-1)) (N : ℝ)
    (J : JointRows hS q Q κ) (i : α) (j : β) :=
  cutVariance N κ (J.listFactor a l N (F i).right) (J.listFactor a l N (G j).right)

lemma transfer (g : Geometry l R N) (hl : L.Nodup) (k : Fin n)
    (u : α → ℝ) (v : β → ℝ) :
    |polarized u v (fun i j =>
      spatialPair (F i) (G j) (Cell.height ∘ a) (probe S k)) -
      polarized u v (spectralTable F G a N (D k))| ≤
    (∑ i, |u i|)*(∑ j, |v j|)*tolerance (probe S k) (Fintype.card ι) R N/2 := by
  rw [abs_sub_comm]
  exact polarized_stability fun i j => ((F i).physical (G j) (D k) a g hl).2

lemma colour_count (hS : IsDefiningSU S) : 0 < (n:ℝ) := by
  have h : 2 ≤ (d:ℝ) := by exact_mod_cast S.two_le
  rw [hS.card]
  nlinarith

theorem correlation_estimate (g : Geometry l R N) (hl : L.Nodup)
    (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0) {T C : ℝ}
    (he : ∀ k : Fin n, |polarized u v (spectralTable F G a N (D k))-T| +
      (∑ i, |u i|)*(∑ j, |v j|)*tolerance (probe S k) (Fintype.card ι) R N/2 ≤ C) :
    let b := Cell.height ∘ a
    |(∫ p, averageTrace S (observed F b u p * observed G b v p)
      ∂Measure.pi (planeLaws d b)) - T| ≤ C := by
  intro b
  have hn := colour_count hS
  let H := fun k => polarized u v (fun i j => spatialPair (F i) (G j) b (probe S k))
  have hb : ∀ i, b i ≤ d := fun i => (Cell.height_lt _).le
  rw [expectation F G hS hb hu hv (g.separated hl)]
  change |(∑ k, H k)/n - T| ≤ C
  have hi : (∑ k, H k)/n - T = (∑ k, (H k - T))/n := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      sub_div,mul_div_cancel_left₀ _ hn.ne']
  rw [hi,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  calc
    _ ≤ ∑ _k : Fin n, C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      exact (abs_sub_le _ (polarized u v (spectralTable F G a N (D k))) _).trans
        ((add_le_add (transfer F G D a g hl k u v) le_rfl).trans
          (by rw [add_comm]; exact he k))
    _ = _ := by simp [mul_comm]

theorem rotation_estimate (g : Geometry l R N) (hl : L.Nodup)
    (hu : ∑ i, u i = 0) {C : ℝ}
    (he : ∀ k : Fin n, polarized u u (spectralTable F F a N (D k)) +
      (∑ i, |u i|)*(∑ j, |u j|)*tolerance (probe S k) (Fintype.card ι) R N/2 ≤ C) :
    let b := Cell.height ∘ a
    (∫ p, ‖observed F b u p‖^2 ∂Measure.pi (planeLaws d b)) ≤ 2*S.V.cT*(n*C) := by
  intro b
  have hb : ∀ i, b i ≤ d := fun i => (Cell.height_lt _).le
  refine (variance F hS hb hu (g.separated hl)).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) S.cV_pos.le))
  calc
    _ ≤ ∑ _k : Fin n, C := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h := (le_abs_self _).trans (transfer F F D a g hl k u u)
      exact (sub_le_iff_le_add'.mp h).trans (he k)
    _ = _ := by simp

end View
end Kpz.Profile.Gauge
