module

public import Squeezing.GraphEnergyThermalLimit
public import Squeezing.VelocityPointerState
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

/-!
# Entropy of arbitrary states at the energy of the polarized product

The bound is on the von Neumann entropy. We diagonalize the density
operator, apply the scalar relative entropy inequality, and compare the
resulting diagonal partition sum with the Gibbs trace by convexity.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Thermal
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
open scoped InnerProductSpace

open Mixed MixedNoise QuarticThermal.Distance
open Filter
open scoped Topology
variable {N : ℕ} {σ H A : Op N} {ι : Type*} [Fintype ι]

structure Density (σ : Op N) : Prop where
  positive : 0 ≤ σ
  trace : basisTrace σ = 1

theorem gibbs_density (hs : H.toLinearMap.IsSymmetric) (β : ℝ) :
    Density (Velocity.Pointer.base H β) := by
  refine ⟨?_,Velocity.Pointer.base_trace hs β⟩
  simpa only [Ward.root_star hs,Velocity.Pointer.base] using Velocity.Pointer.gram_nonneg (Ward.gibbsRoot H β)

theorem spin_dimension (N : ℕ) : Module.finrank ℂ (Space N) = 2^N := by
  simp [Space,finrank_euclideanSpace,Exchange.Config]

namespace Density
variable (d : Density σ)
include d

theorem symmetric : σ.toLinearMap.IsSymmetric :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp d.positive).isSymmetric

def basis := d.symmetric.eigenvectorBasis (spin_dimension N)
def p := d.symmetric.eigenvalues (spin_dimension N)

def entropy := ∑ i, Real.negMulLog (d.p i)

theorem eigen (i : Fin (2^N)) : σ (d.basis i) = (d.p i:ℂ) • d.basis i :=
  d.symmetric.apply_eigenvectorBasis (spin_dimension N) i

theorem nonneg (v : Space N) : 0 ≤ expval σ v :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp d.positive).re_inner_nonneg_right v

theorem p_nonneg (i : Fin (2^N)) : 0 ≤ d.p i := by
  rw [←level_expval σ _ _ (d.basis.norm_eq_one i) (d.eigen i)]
  exact d.nonneg _

theorem trace_in (b : OrthonormalBasis ι ℂ (Space N)) :
    ∑ i, expval σ (b i) = 1 := by
  have ht := d.trace
  rw [Ward.trace_basis σ b] at ht
  simp only [expval,←Complex.re_sum,ht,Complex.one_re]

theorem sum_p : ∑ i, d.p i = 1 := by
  have h := d.trace_in d.basis
  simp_rw [level_expval _ _ _ (d.basis.norm_eq_one _) (d.eigen _)] at h
  exact h

theorem entropy_nonneg : 0 ≤ d.entropy := by
  refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (d.p_nonneg _) ?_
  rw [←d.sum_p]
  exact Finset.single_le_sum (fun j _ => d.p_nonneg j) (Finset.mem_univ _)

theorem diagonal (A : Op N) :
    mean σ A = ∑ i, d.p i * expval A (d.basis i) := by
  rw [mean,GibbsSymmetry.cyclic,Ward.trace_basis _ d.basis,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,d.eigen,map_smul,inner_smul_right,Complex.re_ofReal_mul]
  rfl

omit d in
theorem mean_eigen (b : OrthonormalBasis ι ℂ (Space N)) {e : ι → ℝ}
    (he : ∀ i, A (b i) = (e i:ℂ) • b i) :
    mean σ A = ∑ i, expval σ (b i) * e i := by
  rw [mean,Ward.trace_basis _ b,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp,he,map_smul,inner_smul_right,Complex.re_ofReal_mul,mul_comm]
  rfl

theorem variational [Nonempty ι] {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}
    (he : ∀ i, H (b i) = (E i:ℂ) • b i) (β : ℝ) :
    d.entropy ≤ β*mean σ H + Real.log (partition E β) := by
  let q := fun i => Real.exp (-β*expval H (d.basis i)) / partition E β
  have hq : ∑ i, q i ≤ 1 := by
    unfold q
    rw [←Finset.sum_div,div_le_iff₀ (partition_pos E β),one_mul]
    exact peierls he _ _
  have hi (i) : Real.negMulLog (d.p i) ≤
      β*(d.p i*expval H (d.basis i)) + Real.log (partition E β)*d.p i + (q i-d.p i) := by
    have h₁ : 0 < q i := div_pos (Real.exp_pos _) (partition_pos E β)
    rcases (d.p_nonneg i).eq_or_lt with h0 | hp
    · simpa only [←h0,Real.negMulLog,neg_zero,zero_mul,mul_zero,add_zero,zero_add,
        sub_zero] using h₁.le
    have hl := Real.log_le_sub_one_of_pos (div_pos h₁ hp)
    have hx : Real.log (q i) = -β*expval H (d.basis i)-Real.log (partition E β) := by
      unfold q
      rw [Real.log_div (Real.exp_pos _).ne' (partition_pos E β).ne',
        Real.log_exp]
    rw [Real.log_div h₁.ne' hp.ne',hx] at hl
    have hm := mul_le_mul_of_nonneg_right hl hp.le
    rw [sub_mul _ (1:ℝ),div_mul_cancel₀ _ hp.ne'] at hm
    unfold Real.negMulLog
    linarith only [hm]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,d.sum_p,mul_one,←d.diagonal] at hs
  exact hs.trans (add_le_of_nonpos_right (sub_nonpos.mpr hq))

end Density

variable {c C u R w β δ : ℝ}

theorem Control.entropy_bound (h : Control H c C u R w) (d : Density σ)
    (he : mean σ H ≤ expval H (plusX N) + δ) (hβ : 0 ≤ β) :
    d.entropy ≤ N*Real.exp (-(β*c/2)) + Real.log (N+1) + β*(2*R+u/4+δ) := by
  obtain ⟨b,E,hE⟩ := eigenbasis H h.symmetric
  let : NeZero (2^N) := ⟨by positivity⟩
  linarith only [d.variational hE β,h.log_upper hE hβ,
    mul_le_mul_of_nonneg_left he hβ,mul_le_mul_of_nonneg_left h.polarized hβ,
    mul_le_mul_of_nonneg_left (dilute_upper (β*c/2)) (Nat.cast_nonneg N)]

theorem Control.entropy_log (h : Control H c C u R w) (d : Density σ)
    (he : mean σ H ≤ expval H (plusX N)) : d.entropy ≤ overhead N c u R := by
  have hc := h.positive
  have hl := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (1:ℝ) ≤ N+1)
  have ht : 0 ≤ 2*Real.log (N+1)/c := by positivity
  have hx := h.entropy_bound d (he.trans_eq (add_zero _).symm) ht
  unfold overhead
  linarith only [hx,hl,cutoff N hc,mul_nonneg ht h.axial.le]

section Sequences
variable {n : ℕ → ℕ} {T ρ : ∀ k, Op (n k)} {r W a : ℕ → ℝ}

/-- The entropy per spin vanishes for arbitrary density matrices even
if their energies exceed the polarized energy by a subextensive amount. -/
theorem Family.entropy_density (f : Family T c C u r W) (d : ∀ k, Density (ρ k))
    (ha : Tendsto (fun k => a k / n k) atTop (𝓝 0))
    (he : ∀ᶠ k in atTop, mean (ρ k) (T k) ≤ expval (T k) (plusX (n k)) + a k) :
    Tendsto (fun k => (d k).entropy / n k) atTop (𝓝 0) := by
  obtain ⟨_,h⟩ := f.form.exists
  apply tendsto_order.mpr
  constructor
  · intro ε hε
    exact Eventually.of_forall fun k => hε.trans_le
      (div_nonneg (d k).entropy_nonneg (Nat.cast_nonneg _))
  intro ε hε
  obtain ⟨s,hs,hx⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (half_pos hε)))).exists
  let β := 2*s/c
  have hc := h.positive
  have hβ : 0 ≤ β := by unfold β; positivity
  have hh := f.log_size.add ((((f.small.const_mul 2).add
    (f.sizes.const_div_atTop (u/4))).add ha).const_mul β)
  simp only [mul_zero,add_zero] at hh
  filter_upwards [f.form,he,hh.eventually (gt_mem_nhds (half_pos hε))] with k hk hu he'
  have hn : (0:ℝ) < n k := by exact_mod_cast hk.size
  have hb := hk.entropy_bound (d k) hu hβ
  rw [show β*c/2=s by unfold β; field_simp] at hb
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hb hn.le)
  rw [add_div,add_div,mul_div_cancel_left₀ _ hn.ne']
  change Real.exp (-s) < ε/2 at hx
  change Real.log (n k+1)/n k + β*(2*(r k/n k)+(u/4)/n k+a k/n k) < ε/2 at he'
  rw [mul_div_assoc β,add_div,add_div,mul_div_assoc (2:ℝ)]
  linarith only [hx,he']

end Sequences

end Squeezing.GraphEnergy.Thermal
