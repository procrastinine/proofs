module

public import Kpz.ThermalHierarchy.Transition
public import Kpz.ThermalHierarchy.Gram
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# How the boost fixes the trace Hessian

We index the exchange flow by zero. All variations are finitely supported.
The infinitesimal boost relation is imposed at arbitrary states. Its
first two terms at the product trace determine the gradient and reduce
the entire Hessian to one row.
-/

@[expose] public section
noncomputable section

open Filter Topology Set

namespace Kpz.ThermalHierarchy

abbrev Flows := ℕ →₀ ℝ

def axis (i : ℕ) : Flows := Finsupp.single i 1

def shift : Flows →ₗ[ℝ] Flows := Finsupp.linearCombination ℝ fun i => axis (i+1)

lemma smul_axis (s : ℝ) (i : ℕ) : s • axis i = Finsupp.single i s := by
  simp [axis,Finsupp.smul_single]

@[simp] lemma shift_axis (i : ℕ) : shift (axis i) = axis (i+1) := by
  simp [shift,axis]

lemma shift_zero (x : Flows) : shift x 0 = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i b x _ _ ih =>
    rw [← smul_axis,map_add shift,map_smul shift,shift_axis]
    simp [axis,ih]

lemma shift_succ (x : Flows) (i : ℕ) : shift x (i+1) = x i := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add j b x _ _ ih =>
    rw [← smul_axis,map_add shift,map_smul shift,shift_axis]
    simp [axis,ih,Finsupp.single_apply]

theorem split_flow (x : Flows) : ∃ y, x = x 0 • axis 0 + shift y := by
  induction x using Finsupp.induction with
  | zero => exact ⟨0,by simp⟩
  | single_add i b x _ _ ih =>
    obtain ⟨y,hy⟩ := ih
    cases i with
    | zero =>
      refine ⟨y,?_⟩
      rw [Finsupp.add_apply,Finsupp.single_eq_same,add_smul,add_assoc,← hy,smul_axis]
    | succ i =>
      refine ⟨b • axis i + y,?_⟩
      rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (Nat.succ_ne_zero i).symm,zero_add,
        map_add,map_smul,shift_axis,smul_axis b,add_left_comm,← hy]

theorem shift_injective : Function.Injective shift := by
  intro x y h
  ext i
  rw [← shift_succ,← shift_succ y,h]

theorem axis_expansion (x : Flows) : ∑ i ∈ x.support, x i • axis i = x := by
  simp only [smul_axis]
  exact Finsupp.sum_single x

/-- Differentiation is needed only on finite coordinate spaces. At the
origin the Hessian is represented by a symmetric bilinear form. -/
structure TraceData (M : Flows → ℝ) where
  analytic : ∀ x d : Flows, AnalyticOnNhd ℝ (fun t : ℝ => M (x + t • d)) univ
  boost : ∀ x, direction M x (shift x) = 0
  H : Flows →ₗ[ℝ] Flows →ₗ[ℝ] ℝ
  symm : ∀ x y, H x y = H y x
  variation : ∀ d e, HasDerivAt (fun t : ℝ => direction M (t • d) e) (H d e) 0

namespace TraceData

variable {M : Flows → ℝ} (T : TraceData M)

def A (i j : ℕ) := T.H (axis i) (axis j)

theorem expand (c : Flows) : Gram.quadratic T.A c = T.H c c := by
  calc
    _ = T.H (∑ i ∈ c.support, c i • axis i) (∑ j ∈ c.support, c j • axis j) := by
      simp only [Gram.quadratic,A,map_sum,LinearMap.sum_apply,map_smul,
        LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [T.symm]
    _ = _ := by rw [axis_expansion]

theorem ray_second (c : Flows) : deriv (deriv fun t : ℝ => M (t • c)) 0 = T.H c c := by
  simpa only [direction_ray] using (T.variation c c).deriv

include T

theorem along {t : ℝ} (x : Flows) (ht : t ≠ 0) : direction M (t • x) (shift x) = 0 := by
  have h := T.boost (t • x)
  rw [map_smul,direction_smul_of_diff _ _ _
    (fun s => (T.analytic _ _ s (mem_univ _)).differentiableAt)] at h
  exact (mul_eq_zero.mp h).resolve_left ht

theorem trace_gradient (x : Flows) : direction M 0 (shift x) = 0 := by
  have ha := (T.variation x (shift x)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hb : (fun t : ℝ => direction M (t • x) (shift x)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact T.along x ht
  simpa only [zero_smul] using tendsto_nhds_unique_of_eventuallyEq ha tendsto_const_nhds hb

theorem boost_null (x : Flows) : T.H x (shift x) = 0 := by
  have he : (fun t : ℝ => direction M (t • x) (shift x)) = fun _ => 0 := by
    funext t
    by_cases ht : t = 0
    · rw [ht,zero_smul,T.trace_gradient]
    exact T.along x ht
  have hd := T.variation x (shift x)
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem skew (x y : Flows) : T.H x (shift y) = - T.H (shift x) y := by
  have h := T.boost_null (x+y)
  simp only [map_add, LinearMap.add_apply, T.boost_null, T.symm y (shift x)] at h
  linarith

theorem recurrence (i j : ℕ) : T.A i (j+1) = -T.A (i+1) j := by
  simpa only [A,shift_axis] using T.skew (axis i) (axis j)

/-- The data after the two-site trace calculation. Only the exchange
row is supplied. -/
structure Edges where
  ι : Type
  [finite : Fintype ι]
  weight : ι → ℝ
  inverseGap : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  nonzero : ∃ i, 0 < weight i
  positive : ∀ i, 0 < inverseGap i
  row : ∀ i, T.H (axis i) (axis 0) = (i.factorial:ℝ) *
    ∑ e, weight e * (Gram.phase (inverseGap e) i).re

attribute [instance] Edges.finite

theorem spectrum (G : T.Edges) : Gram.Spectrum T.A G.weight G.inverseGap :=
  ⟨G.nonneg,G.nonzero,G.positive,T.recurrence,G.row⟩

theorem trace_bound (G : T.Edges) {c : Flows} {n : ℕ}
    (hn : ∀ i ∈ c.support, i ≤ n) (hc : c n ≠ 0) :
    ∑ e, G.weight e * (c n * n.factorial * (G.inverseGap e)^n)^2 ≤
      deriv (deriv fun t : ℝ => M (t • c)) 0 := by
  rw [T.ray_second,← T.expand]
  exact (T.spectrum G).bound c hn hc

theorem potential (G : T.Edges) (hz : M 0 = 0) (hc : ConvexOn ℝ univ M) :
    CutPotential M := by
  refine ⟨hz,hc,T.analytic,fun c h => ?_⟩
  rw [T.ray_second,← T.expand]
  exact (T.spectrum G).pos h

end TraceData

/-- A first-order boost uniqueness theorem. If two functions obey the
boost identity and have the same exchange derivative, they differ by a
constant. This version uses translations and does not need second
partial derivatives. -/
theorem boost_constant (D : Flows → ℝ)
    (hd : ∀ x d, Differentiable ℝ (fun t : ℝ => D (x + t • d)))
    (ha : ∀ x d e, direction D x (d + e) = direction D x d + direction D x e)
    (he : ∀ x, direction D x (axis 0) = 0)
    (hb : ∀ x, direction D x (shift x) = 0) (x : Flows) :
    D x = D 0 := by
  have ht (d : Flows) (h : ∀ y, direction D y d = 0) (y : Flows) (s : ℝ) :
      D (y + s • d) = D y := by
    simpa using is_const_of_deriv_eq_zero (hd y d)
      (fun t => by rw [← direction_shift,h]) s 0
  have hi (i : ℕ) (y : Flows) : direction D y (axis i) = 0 := by
    induction i generalizing y with
    | zero => exact he y
    | succ i ih =>
      have h := hb (y + axis i)
      rw [map_add,shift_axis,ha] at h
      have hf (d : Flows) : direction D (y + axis i) d = direction D y d := by
        have eq : (fun t : ℝ => D (y + axis i + t • d)) = fun t : ℝ => D (y + t • d) := by
          ext t
          rw [add_right_comm]
          simpa using ht _ ih (y + t • d) 1
        rw [direction,direction,eq]
      rwa [hf,hf,hb,zero_add] at h
  induction x using Finsupp.induction with
  | zero => rfl
  | single_add i b x _ _ ih =>
    rw [add_comm,← smul_axis,ht _ (hi i),ih]

end Kpz.ThermalHierarchy
