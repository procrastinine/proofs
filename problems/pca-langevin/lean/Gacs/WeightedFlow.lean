import Gacs.CA

/-!
# Stability of a finite linear evolution from its columns

The weights need only be nonnegative. In particular some parts of a density
matrix can be much smaller in this estimate than its diagonal. The Euler
bound on a column takes account of the loss term of the generator before
taking absolute values. It therefore keeps the decay caused by observation.
-/

open Filter Set Topology Real

noncomputable section

namespace Gacs.Readout

variable {X : Type*} [Fintype X]

abbrev Vec (X : Type*) := X → ℂ

def mass (w : X → ℝ) (u : Vec X) : ℝ := ∑ x, w x * ‖u x‖

variable {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)

include hw in
theorem mass_nonneg (u : Vec X) : 0 ≤ mass w u :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (norm_nonneg _)

@[simp] theorem mass_zero (w : X → ℝ) : mass w 0 = 0 := by simp [mass]

include hw in
theorem mass_add (u v : Vec X) : mass w (u + v) ≤ mass w u + mass w v := by
  rw [mass, mass, mass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (hw x)

include hw in
theorem mass_sub (u v : Vec X) : mass w (u - v) ≤ mass w u + mass w v := by
  rw [mass, mass, mass, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Pi.sub_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (hw x)

@[simp] theorem mass_neg (w : X → ℝ) (u : Vec X) : mass w (-u) = mass w u := by simp [mass]

theorem mass_scale (w : X → ℝ) (c : ℂ) (u : Vec X) :
    mass w (c • u) = ‖c‖ * mass w u := by
  unfold mass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, norm_smul, mul_left_comm]

theorem mass_smul (w : X → ℝ) (u : Vec X) {c : ℝ} (hc : 0 ≤ c) :
    mass w (c • u) = c * mass w u := by
  unfold mass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_left_comm]

include hw in
theorem mass_sum {I : Type*} (S : Finset I) (v : I → Vec X) :
    mass w (∑ i ∈ S, v i) ≤ ∑ i ∈ S, mass w (v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mass_add hw ..).trans (add_le_add le_rfl ih)

theorem mass_continuous (w : X → ℝ) : Continuous (mass w) := by
  unfold mass
  fun_prop

variable [DecidableEq X]

def atom (i : X) : Vec X := Pi.single i 1

@[simp] theorem mass_atom (w : X → ℝ) (i : X) : mass w (atom i) = w i := by
  simp [mass, atom, Pi.single_apply, apply_ite norm]

theorem atom_decomp (u : Vec X) : ∑ i, u i • atom i = u := by
  ext x
  simp [Finset.sum_apply, atom, Pi.single_apply]

/-- A linear operator specified on point masses. -/
def columns (B : X → Vec X) : Vec X →ₗ[ℂ] Vec X where
  toFun u := ∑ x, u x • B x
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum, mul_smul]

@[simp] theorem columns_atom (B : X → Vec X) (x : X) : columns B (atom x) = B x := by
  simp [columns, atom, Pi.single_apply]

include hw in
theorem mass_linear (B : Vec X →ₗ[ℂ] Vec X) {a : ℝ}
    (h : ∀ i, mass w (B (atom i)) ≤ a * w i) (u : Vec X) :
    mass w (B u) ≤ a * mass w u := by
  conv => lhs; rw [← atom_decomp u, map_sum]
  apply (mass_sum hw ..).trans
  rw [mass, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, mass_scale, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)


omit [DecidableEq X] in
include hw in
theorem slope_bound (u : ℝ → Vec X) {x y c : ℝ}
    (hy : x < y) (h : 0 ≤ 1 - (y-x) * c) :
    (y-x)⁻¹ * (mass w (u y) - mass w (u x)) ≤
      mass w (slope u x y + c • u x) - c * mass w (u x) := by
  have hp : 0 < y-x := by linarith
  have he : u y = (y-x) • (slope u x y + c • u x) + (1-(y-x)*c) • u x := by
    rw [slope_def_module, smul_add, smul_inv_smul₀ hp.ne', sub_smul (1:ℝ), one_smul, mul_smul]
    abel
  have hm := mass_add hw ((y-x) • (slope u x y + c • u x)) ((1-(y-x)*c) • u x)
  rw [← he, mass_smul w _ hp.le, mass_smul w _ h] at hm
  rw [inv_mul_le_iff₀ hp]
  linarith

omit [DecidableEq X] in
include hw in
theorem flow_bound (u : ℝ → Vec X) (d : ℝ → Vec X)
    (hd : ∀ t, HasDerivAt u (d t) t)
    {c K δ ε T : ℝ} (ht : 0 ≤ T)
    (h₀ : mass w (u 0) ≤ δ)
    (h : ∀ t ∈ Ico 0 T, mass w (d t + c • u t) ≤ (c+K) * mass w (u t) + ε) :
    mass w (u T) ≤ gronwallBound δ K ε T := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  let f := fun t => mass w (d t + c • u t) - c * mass w (u t)
  have hh : ∀ x ∈ Ico 0 T, ∀ r, f x < r →
      ∃ᶠ z in 𝓝[>] x, (z-x)⁻¹ * (mass w (u z) - mass w (u x)) < r := by
    intro x _ r hr
    have hl : Tendsto (fun z => mass w (slope u x z + c • u x) - c * mass w (u x))
        (𝓝[>] x) (𝓝 (f x)) :=
      ((mass_continuous w).continuousAt.tendsto.comp
        (((hd x).tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).add_const (c • u x))).sub_const _
    have hh : ∀ᶠ z in 𝓝[>] x, 0 < 1-(z-x)*c := by
      have hg : Continuous (fun z => 1 - (z-x)*c) := by fun_prop
      exact (hg.continuousWithinAt).eventually (lt_mem_nhds (by simp))
    apply Eventually.frequently
    filter_upwards [hl.eventually (gt_mem_nhds hr), hh, self_mem_nhdsWithin] with z hz ha hb
    exact lt_of_le_of_lt (slope_bound hw u hb ha.le) hz
  have H := le_gronwallBound_of_liminf_deriv_right_le
    ((mass_continuous w).comp hc).continuousOn hh h₀
    (K := K) (ε := ε) (by intro t hx; unfold f; simp only [Function.comp_apply]; linarith [h t hx])
    T ⟨ht, le_rfl⟩
  simpa using H

include hw in
/-- Perturbation estimate for a generator `L` whose shift by `c` has
small weighted column sums. The constant `K` can be much smaller than `c`. -/
theorem residual_bound (L : Vec X →ₗ[ℂ] Vec X) (u v v' : ℝ → Vec X)
    (hu : ∀ t, HasDerivAt u (L (u t)) t) (hv : ∀ t, HasDerivAt v (v' t) t)
    {c K δ ε T : ℝ} (ht : 0 ≤ T)
    (hB : ∀ i, mass w (L (atom i) + c • atom i) ≤ (c + K) * w i)
    (h₀ : mass w (u 0 - v 0) ≤ δ)
    (hr : ∀ t ∈ Ico 0 T, mass w (L (v t) - v' t) ≤ ε) :
    mass w (u T - v T) ≤ gronwallBound δ K ε T := by
  let B : Vec X →ₗ[ℂ] Vec X := L + c • LinearMap.id
  refine flow_bound hw (fun t => u t - v t) (fun t => L (u t) - v' t)
    (fun t => (hu t).sub (hv t)) (c := c) ht h₀ ?_
  intro t hx
  have he : L (u t) - v' t + c • (u t - v t) =
      B (u t - v t) + (L (v t) - v' t) := by
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, smul_sub]
    abel
  rw [he]
  exact (mass_add hw ..).trans (add_le_add (mass_linear hw B hB _) (hr t hx))

end Gacs.Readout
