import Kpz.Ballistic.Response
import Kpz.Ballistic.Sublinear

/-!
# Selecting a convergent family of finite registers

For direct sums we will select widths where the top field eigenvalue
is separated from earlier levels. Compactness preserves this restriction
when we pass to a convergent subsequence.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Gaps

variable {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    [∀ s, Nonempty (ι s)] (A : ∀ s, Generators 𝔤 (ι s))

def perWidth (p : Fin N → ℝ) (s : ℕ) := (s:ℝ)⁻¹ • polarization (A s) p

def Concentrated (p : Fin N → ℝ) (φ : ℕ → ℕ) : Prop :=
  ∀ q ∈ Drude.center 𝔤 p, ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    deviation (-(A (φ i)).act p) 1 ((A (φ i)).act q) ≤
      C * Real.sqrt (error (Fintype.card (ι (φ i))))

omit [∀ s, Nonempty (ι s)] in
theorem select {P : ℕ → Prop} {B c : ℝ} (hc : 0 < c)
    (hf : ∃ᶠ s in atTop, P s ∧ ‖perWidth A p s‖ ≤ B ∧ c ≤ p ⬝ᵥ perWidth A p s) :
    ∃ w ∈ Drude.center 𝔤 p, 0 < p ⬝ᵥ w ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i, P (φ i)) ∧ Tendsto (perWidth A p ∘ φ) atTop (𝓝 w) := by
  obtain ⟨f,hf,h⟩ := extraction_of_frequently_atTop hf
  obtain ⟨w,_,g,hg,hw⟩ := (isCompact_closedBall (0 : Fin N → ℝ) B).tendsto_subseq
    (x:=perWidth A p ∘ f) (fun i => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (h i).2.1)
  have hcen : w ∈ Drude.center 𝔤 p := by
    apply (Drude.center 𝔤 p).isClosed_of_finiteDimensional.mem_of_tendsto hw
    exact .of_forall fun i => Submodule.smul_mem _ _ (polarization_center (A (f (g i))) p)
  refine ⟨w,hcen,?_,f ∘ g,hf.comp hg,fun i => (h (g i)).1,hw⟩
  have ht : Tendsto (fun i => p ⬝ᵥ perWidth A p (f (g i))) atTop (𝓝 (p ⬝ᵥ w)) :=
    tendsto_finsetSum _ fun b _ => (tendsto_pi_nhds.mp hw b).const_mul _
  exact hc.trans_le (ge_of_tendsto ht (.of_forall fun i => (h (g i)).2.2))

lemma response_limit {φ : ℕ → ℕ} (hφ : StrictMono φ) (hv : Concentrated A p φ)
    (hq : q ∈ Drude.center 𝔤 p) (hn : ∃ k : ℕ, ∀ᶠ s in atTop, Fintype.card (ι s) ≤ (s+1)^k) (b : Fin N) :
    Tendsto (fun i => deriv (field (A (φ i)) p q b) 0 / (φ i:ℂ)) atTop (𝓝 0) := by
  obtain ⟨v,hv',he⟩ := component (Drude.center 𝔤 p) b
  obtain ⟨L,hL,hl⟩ := hv q hq
  obtain ⟨M,hM,hm⟩ := hv v hv'
  have ht := ((sublinear (n:=fun s => Fintype.card (ι s)) hn).comp
    hφ.tendsto_atTop).const_mul (L*M)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hl,hm] with i hi hi'
  rw [norm_div,Complex.norm_natCast,Function.comp_apply,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (response _ hq b he).trans ((mul_le_mul hi hi' (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (error_pos _).le]

end Gaps

end Kpz.Ballistic
