module

public import Quench.Protocol.PowerFactor

/-!
# Trace Hölder for products of normalized spectral powers

Each real exponent is allowed to vanish. At a vertex one factor
has real exponent one. By cyclicity all other factors form a
contraction against which that factor is tested. The simplex
interpolation theorem gives the same bound throughout.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

namespace PowerFactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def product : List (PowerFactor H) → (ℕ → ℂ) → (H →ₗ[ℂ] H)
  | [], _ => 1
  | A :: L, z => A.op (z 0) * product L (fun i => z (i+1))

theorem product_contraction (L : List (PowerFactor H)) {z : ℕ → ℂ}
    (hz : ∀ i < L.length, 0 ≤ (z i).re) : Contractive (product L z) := by
  induction L generalizing z with
  | nil => exact contractive_one
  | cons A L ih =>
    exact (A.contraction (hz 0 (by simp))).mul
      (ih (z := fun i => z (i+1)) (fun i hi => hz _ (Nat.succ_lt_succ hi)))

theorem product_vertex (L : List (PowerFactor H)) {B : H →ₗ[ℂ] H} (hb : Contractive B)
    {z : ℕ → ℂ} (hz : ∀ i < L.length, 0 ≤ (z i).re)
    {j : ℕ} (hj : j < L.length) (he : (z j).re = 1) :
    ‖LinearMap.trace ℂ H (B * product L z)‖ ≤ 1 := by
  induction L generalizing z j B with
  | nil => simp at hj
  | cons A L ih =>
    have ht : ∀ i < L.length, 0 ≤ (z (i+1)).re := fun i hi => hz _ (Nat.succ_lt_succ hi)
    rw [product,← mul_assoc]
    cases j with
    | zero =>
      rw [LinearMap.trace_mul_cycle]
      exact A.trace he ((product_contraction L ht).mul hb)
    | succ j =>
      exact ih (hb.mul (A.contraction (hz _ (by simp)))) ht (Nat.lt_of_succ_lt_succ hj) he

theorem product_differentiable (L : List (PowerFactor H)) {g : ℂ → ℕ → ℂ}
    (hg : ∀ i, Differentiable ℂ (fun s => g s i)) (x : H) :
    Differentiable ℂ (fun s => product L (g s) x) := by
  induction L generalizing g with
  | nil => exact differentiable_const _
  | cons A L ih =>
    exact A.differentiable (hg 0) (ih (g := fun s i => g s (i+1)) (fun i => hg (i+1)))

theorem product_entire [FiniteDimensional ℂ H] (L : List (PowerFactor H)) :
    EntireLines (fun z => LinearMap.trace ℂ H (product L z)) := by
  let e := stdOrthonormalBasis ℂ H
  intro g hg
  simp only [LinearMap.trace_eq_sum_inner _ e]
  apply Differentiable.fun_sum
  exact fun i _ => (innerSL ℂ (e i)).differentiable.comp (product_differentiable L hg _)

theorem trace_holder [FiniteDimensional ℂ H] (L : List (PowerFactor H)) {z : ℕ → ℂ}
    (hz : ∀ i < L.length, 0 ≤ (z i).re) (hm : ∑ i ∈ Finset.range L.length, (z i).re = 1) :
    ‖LinearMap.trace ℂ H (product L z)‖ ≤ 1 := by
  apply simplex_interpolation (Finset.range L.length) _ (product_entire L)
    (M := Module.finrank ℂ H) _ _ (z := z) ⟨fun i hi => hz i (Finset.mem_range.mp hi),hm⟩
  · intro w hw
    exact (product_contraction L (z := w)
      (fun i hi => hw.nonnegative _ (Finset.mem_range.mpr hi))).trace
  intro w j hj he hu
  rw [← one_mul (product L w)]
  apply product_vertex L contractive_one _ (Finset.mem_range.mp hj) he
  intro i hi
  by_cases hij : i = j
  · rw [hij,he]; exact zero_le_one
  rw [hu i (Finset.mem_range.mpr hi) hij]

end PowerFactor

end Quench.Protocol
end
