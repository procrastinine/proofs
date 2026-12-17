import Kpz.ThermalState.FusionBoundary

/-!
# The shifted source equation in distributions
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open scoped BoundedContinuousFunction

variable (φ : ℝ →ᵇ ℂ) {x : Atoms} {y : ℝ}

def testSum (φ : ℝ →ᵇ ℂ) (f : ℂ → ℂ) (y : ℝ) : ℂ :=
  ∫ u : ℝ, φ u * (f (u+Complex.I*y) + f (u-Complex.I*y))

lemma testSum_eval (h : Supported x 1) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    testSum φ (fun z => read z x) y =
      ∑ k ∈ x.support, x k * ∫ u, φ u * edgePair k y u := by
  have he (u : ℝ) : φ u * (read (u+Complex.I*y) x + read (u-Complex.I*y) x) =
      ∑ k ∈ x.support, x k * (φ u * edgePair k y u) := by
    rw [read_apply,read_apply,←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [edgePair,read_atom,read_atom]; ring
  unfold testSum
  simp only [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro k hk
    exact (edge_integrable φ (le_of_not_gt fun hn => Finsupp.mem_support_iff.mp hk (h _ hn))
      hy hy').const_mul _

lemma testSum_limit (h : Supported x 1) :
    Tendsto (testSum φ (fun z => read z x)) (𝓝[<] (1/2:ℝ))
      (𝓝 (testSum φ (fun z => read z x) (1/2) + x 1 * (((2*π:ℝ):ℂ)*φ 0))) := by
  have he := tendsto_finsetSum x.support fun k hk =>
    (edge_limit φ (le_of_not_gt fun hn => Finsupp.mem_support_iff.mp hk (h _ hn))).const_mul
      (x k)
  simp only [mul_add,Finset.sum_add_distrib] at he
  have hs : (∑ k ∈ x.support, x k * (if k = 1 then ((2*π:ℝ):ℂ)*φ 0 else 0)) =
      x 1 * (((2*π:ℝ):ℂ)*φ 0) := by
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq']
    split
    · rfl
    · rename_i ha;rw [Finsupp.notMem_support_iff.mp ha,zero_mul]
  rw [hs,←testSum_eval φ h (by norm_num : 0 ≤ (1/2:ℝ)) le_rfl] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with y hy hy'
  exact (testSum_eval φ h (le_of_lt hy') (le_of_lt hy)).symm

def inward (X : Layers d) (n : ℕ) (a : Jet.Plane d) (u : ℂ) :=
  (if n = 0 then 0 else read u (weighted X (n-1) a)) +
    read u (weighted X (n+1) a) +
    ∑ b ∈ adjacent a, (base (b,n):ℂ) * view X b n u

lemma LaplaceData.boundary {X : Layers d} {M : Means} {b m : ℕ}
    (h : LaplaceData X M b m) (he : TraceRelation d M) (n : ℕ) (a : Jet.Plane d)
    (u : ℝ) :
    (view X a n (u+Complex.I*(1/2:ℝ)) + view X a n (u-Complex.I*(1/2:ℝ))) =
      inward X n a u := by
  have heq := congrArg (read u) (congrFun (congrFun (h.solves he) n) a)
  have hz : read u (point d b m n a) = 0 := by
    rw [point];split <;> simp [read_origin]
  have hh : (Complex.I*((1/2:ℝ):ℂ)) = tip := by unfold tip;push_cast;ring
  rw [equation_weighted,map_sub,map_sub,map_sub,read_Z,map_sum,hz] at heq
  simp only [map_smul,smul_eq_mul,apply_ite (read u),map_zero] at heq
  rw [hh,view,view,inward]
  unfold view
  linear_combination heq

theorem SourceModel.shift {site : RowIndex d} {T : AtomTable} {N : ℕ → ℂ → ℂ}
    (h : SourceModel site T N) (i : RowIndex d) :
    Tendsto (testSum φ (siteSource site T N i)) (𝓝[<] (1/2:ℝ))
      (𝓝 ((∫ u : ℝ, φ u * inward (siteLayers site T) i.2 i.1 u) +
        if i = site then ((2*π:ℝ):ℂ)*φ 0 else 0)) := by
  rcases i with ⟨a,n⟩
  have hs := testSum_limit φ (h.data.supports n a)
  have he : testSum φ (view (siteLayers site T) a n) (1/2) =
      ∫ u : ℝ, φ u * inward (siteLayers site T) n a u := by
    unfold testSum
    simp_rw [h.data.boundary h.fusion]
  change Tendsto (testSum φ (view (siteLayers site T) a n)) _
    (𝓝 (testSum φ (view (siteLayers site T) a n) (1/2)+_)) at hs
  rw [he,h.data.first] at hs
  rw [siteSource_eq]
  have hk : a.val + 1 = site.1.val + 1 ∧ n+1=site.2+1 ↔ (a,n) = site := by
    simp [Prod.ext_iff,Fin.ext_iff]
  simpa only [hk,ite_mul,one_mul,zero_mul] using hs

end Kpz.ThermalState.Fusion
