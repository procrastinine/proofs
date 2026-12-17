import Kpz.ThermalCells.Microscopic
import Kpz.ThermalTransport.Ward

/-!
# Momentum before and after grouping into cells

At physical momentum k the cell momentum is m k, and the internal
positions enter with their exact phases. At k = 0 this says to add
the observables in a cell before computing the covariance.
-/

noncomputable section
open Finset Filter
open scoped InnerProductSpace Topology

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {m : ℕ} [NeZero m]

open Offset Kpz.Setting
open scoped ComplexConjugate

theorem phi_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → H} {b : κ → H}
    (ha : ∀ i, a i ∈ E.core) (hb : ∀ j, b j ∈ E.core) (k t : ℝ) :
    E.phi (∑ i, a i) (∑ j, b j) k t = ∑ i, ∑ j, E.phi (a i) (b j) k t := by
  simp only [phi,map_sum,sum_inner]
  simp only [inner_sum,Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun i _ =>
    summable_sum fun j _ => E.summable_phi (ha i) (hb j) k t)]
  exact Finset.sum_congr rfl fun i _ =>
    Summable.tsum_finsetSum (fun j _ => E.summable_phi (ha i) (hb j) k t)

def winding (a : Fibres m H) (k : ℝ) (i : Fin m) := ph k i.val • a i

def amplitude (a : Fibres m H) (k : ℝ) := ∑ i, winding a k i

omit [NeZero m] [CompleteSpace H] in
lemma amplitude_zero (a : Fibres m H) : amplitude a 0 = ∑ i, a i := by
  simp [amplitude,winding,Kpz.Setting.ph]

lemma winding_mem {a : Fibres m H} (ha : a ∈ (E.induced m).core)
    (k : ℝ) (i : Fin m) : winding a k i ∈ E.core :=
  E.core.smul_mem _ ((E.induced_mem a).mp ha i)

lemma amplitude_mem {a : Fibres m H} (ha : a ∈ (E.induced m).core)
    (k : ℝ) : amplitude a k ∈ E.core :=
  E.core.sum_mem fun i _ => E.winding_mem ha k i

lemma offset_phase (i : Fin m) (k : ℝ) (x : ℤ) :
    ph k x = conj (ph k i.val) * ph k (slot i x).val * ph (m*k) (carry i x) := by
  have he : x = -(i.val:ℤ) + (slot i x).val + m*carry i x := by
    have := balance i x
    omega
  conv_lhs => rw [he,ph_add,ph_add,ph_neg]
  congr 1
  unfold ph
  push_cast
  ring_nf

def series (a b : Fibres m H) (k t : ℝ) (i : Fin m) (p : Fin m × ℤ) :=
  ph (m*k) p.2 * ⟪winding a k i,E.T p.2 (E.U t (winding b k p.1))⟫_ℂ

lemma evaluate_series (a b : Fibres m H) (k t : ℝ) (i : Fin m) (x : ℤ) :
    E.series a b k t i (travel i x) =
      ph k x * ⟪a i,E.T (carry i x) (E.U t (b (slot i x)))⟫_ℂ := by
  simp only [series,travel,Equiv.coe_fn_mk,winding,map_smul,inner_smul_left,inner_smul_right]
  rw [offset_phase i k x]
  ring

lemma series_summable {a b : Fibres m H} (ha : a ∈ (E.induced m).core)
    (hb : b ∈ (E.induced m).core) (k t : ℝ) (i : Fin m) :
    Summable (E.series a b k t i) := by
  refine Summable.of_norm ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ?_)
  exact ⟨fun j => (E.summable_phi (E.winding_mem ha k i) (E.winding_mem hb k j) _ _).norm,
    (hasSum_fintype _).summable⟩

theorem induced_phi {a b : Fibres m H} (ha : a ∈ (E.induced m).core)
    (hb : b ∈ (E.induced m).core) (k t : ℝ) :
    (E.induced m).phi a b k t = E.phi (amplitude a k) (amplitude b k) (m*k) t := by
  have he (x : ℤ) : ph k x * ⟪a,(E.induced m).T x ((E.induced m).U t b)⟫_ℂ =
      ∑ i, (E.series a b k t i ∘ travel i) x := by
    simp only [E.induced_pair,Finset.mul_sum,Function.comp_apply,E.evaluate_series]
  rw [amplitude,amplitude,E.phi_sum (E.winding_mem ha k) (E.winding_mem hb k)]
  conv_lhs => unfold phi
  simp only [he]
  rw [Summable.tsum_finsetSum (fun i _ => (travel i).summable_iff.mpr
    (E.series_summable ha hb k t i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_def,(travel i).tsum_eq,(E.series_summable ha hb k t i).tsum_prod,tsum_fintype]
  rfl

theorem induced_zero {a b : Fibres m H} (ha : a ∈ (E.induced m).core)
    (hb : b ∈ (E.induced m).core) (t : ℝ) :
    (E.induced m).phi a b 0 t = E.phi (∑ i, a i) (∑ i, b i) 0 t := by
  rw [E.induced_phi ha hb,amplitude_zero,amplitude_zero,mul_zero]

end Kpz.ThermalTransport.Equilibrium
