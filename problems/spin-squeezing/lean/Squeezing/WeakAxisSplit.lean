module

public import Squeezing.WeakAxisResolvent
public import Squeezing.WeakAxisTrace

@[expose] public section

/-!
# Bounds on both pieces of the polarized input

The energy width is the inverse squared length of the trace test.
This choice balances its zeroth and first difference terms.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} [NeZero N] {b : ℕ} {g a h : ℝ} {v w : Space N}


namespace Resolvent

theorem source_bound (hb : 0 < b) (hN : b < N) (hh : h = 1/(b:ℝ)^2) (ha : g*a ≤ h)
    (hk : ∀ u, expval (kinetic N) u ≤ 2*expval (generator N g) u + 4*g*a*‖u‖^2)
    {φ : Space N} (hφ : -I • (generator N g φ) = (h:ℂ) • (φ-plusX N)) :
    let v := plusX N-φ
    ‖⟪v,generator N g (plusX N)⟫_ℂ‖ ≤ 7*g^2*N*b := by
  let v := plusX N-φ
  let x := ‖⟪v,generator N g (plusX N)⟫_ℂ‖
  change x ≤ _
  have hc : h*‖v‖^2 ≤ x ∧ |expval (generator N g) v| ≤ x :=
    parts (generator_star _ _) hφ
  have he : expval (kinetic N) v ≤ 6*x := by
    linarith only [hk v,hc.1,le_trans (le_abs_self _) hc.2,
      mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖)]
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hd : ‖v‖^2/(b:ℝ) ≤ (b:ℝ)*x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc.1 hb'.le)
    rw [hh]
    exact le_of_eq (by field_simp)
  have hu : ‖v‖^2/(b:ℝ)+(b:ℝ)*expval (kinetic N) v ≤ 7*b*x := by
    linarith only [hd,mul_le_mul_of_nonneg_left he hb'.le]
  have ht : x^2 ≤ g^2*N*(7*b*x) := (source_trace hb hN g v).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  by_cases hx : 0 < x
  · apply (mul_le_mul_iff_left₀ hx).mp
    linarith only [ht]
  exact (not_lt.mp hx).trans (by positivity)

theorem width (hb : 0 < b) (hg : 0 < g) (hh : h = 1/(b:ℝ)^2)
    {φ : Space N} (hφ : -I • (generator N g φ) = (h:ℂ) • (φ-plusX N))
    (hv : h*‖plusX N-φ‖^2 ≤ 7*g^2*N*b) :
    ‖generator N g φ‖ ≤ 3*g*Real.sqrt N/Real.sqrt b := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hp : 0 < h := by rw [hh]; positivity
  rw [norm_eq hp hφ]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ)),
    Real.sq_sqrt hb'.le,sq h,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hv hp.le) ?_
  rw [hh]
  field_simp
  nlinarith only [show 0 ≤ g^2*N by positivity]

end Resolvent

theorem split (hb : 0 < b) (hN : b < N) (hg : 0 < g) (hh : h = 1/(b:ℝ)^2)
    (ha : g*a ≤ h)
    (hk : ∀ u, expval (kinetic N) u ≤ 2*expval (generator N g) u + 4*g*a*‖u‖^2) :
    ∃ φ : Space N, ‖φ‖ ≤ 1 ∧ -I • (generator N g φ) = (h:ℂ) • (φ-plusX N) ∧
      ‖generator N g φ‖ ≤ 3*g*Real.sqrt N/Real.sqrt b ∧
      h*‖plusX N-φ‖^2 + |expval (generator N g) (plusX N-φ)| ≤ 14*g^2*N*b := by
  have hp : 0 < h := by rw [hh]; positivity
  obtain ⟨φ,h₁,hφ⟩ := Resolvent.solve (generator_star N g) hp (plusX N)
  obtain ⟨h₂,h₃⟩ := Resolvent.parts (generator_star _ _) hφ
  have hc := Resolvent.source_bound hb hN hh ha hk hφ
  rw [plusX_norm] at h₁
  exact ⟨φ,h₁,hφ,Resolvent.width hb hg hh hφ (h₂.trans hc),by linarith only [h₂,h₃,hc]⟩

end Squeezing.WeakAxis
