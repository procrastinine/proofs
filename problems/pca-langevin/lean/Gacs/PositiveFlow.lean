import Gacs.SpinEntries

/-!
# Positive evolution by shifted generators

A linear map preserves the cone tested by real functionals if it sends each
generator of the cone into it. Apply this observation to every term of the
exponential. A scalar shift and a perturbation tending to zero allow a
Hamiltonian commutator as well as ordinary jumps.
-/

open Filter Topology NormedSpace

noncomputable section

namespace Gacs.Readout

variable {X Y A : Type*} [Fintype X] [Fintype Y]

abbrev Op (X : Type*) := Vec X →ₗ[ℂ] Vec X

def realMap (L : Op X) : Vec X →L[ℝ] Vec X :=
  (L.restrictScalars ℝ).toContinuousLinearMap

@[simp] theorem realMap_apply (L : Op X) (x : Vec X) : realMap L x = L x := rfl

def Test (q : A → Vec X) (f : Vec X →ₗ[ℝ] ℝ) := ∀ a, 0 ≤ f (q a)

def Preserves (q : A → Vec X) (B : Vec X →L[ℝ] Vec X) :=
  ∀ (f : Vec X →ₗ[ℝ] ℝ), Test q f → ∀ a, 0 ≤ f (B (q a))

omit [Fintype X] in
theorem Preserves.pow {q : A → Vec X} {B : Vec X →L[ℝ] Vec X} (h : Preserves q B)
    (n : ℕ) : Preserves q (B^n) := by
  induction n with
  | zero =>
    intro f hf a
    rw [pow_zero, one_apply_eq_self]
    apply hf
  | succ n ih =>
    intro f hf a
    rw [pow_succ', mul_apply_eq_comp]
    exact ih (f.comp B.toLinearMap) (h f hf) a

theorem Preserves.exp {q : A → Vec X} {B : Vec X →L[ℝ] Vec X} (h : Preserves q B)
    {t : ℝ} (ht : 0 ≤ t) : Preserves q (NormedSpace.exp (t • B)) := by
  intro f hf a
  have hb : Preserves q (t • B) := by
    intro g hg b
    rw [smul_apply, map_smul, smul_eq_mul]
    exact mul_nonneg ht (h g hg b)
  have hs := exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)
  have he := (hs.mapL (ContinuousLinearMap.apply ℝ (Vec X) (q a))).mapL
    f.toContinuousLinearMap
  refine ge_of_tendsto he.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ f (((i.factorial : ℝ)⁻¹ • (t • B)^i) (q a))
  rw [smul_apply, map_smul, smul_eq_mul]
  exact mul_nonneg (by positivity) (hb.pow i f hf a)

theorem Preserves.shift {q : A → Vec X} {B : Vec X →L[ℝ] Vec X} {c : ℝ}
    (h : Preserves q (B + c • (1 : Vec X →L[ℝ] Vec X))) {t : ℝ} (ht : 0 ≤ t) :
    Preserves q (NormedSpace.exp (t • B)) := by
  intro f hf a
  let _ : NormedAlgebra ℚ (Vec X →L[ℝ] Vec X) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hc : Commute (t • B) ((t*c) • (1 : Vec X →L[ℝ] Vec X)) := by
    change (t • B) * _ = _ * (t • B)
    ext v
    simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_smul]
    rw [smul_comm]
  have he := h.exp ht f hf a
  rw [smul_add, smul_smul, exp_add_of_commute hc,
    ← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
    mul_apply_eq_comp, ContinuousLinearMap.algebraMap_apply, map_smul,
    map_smul, smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_right he (Real.exp_pos _)

/-- The regularized generator has to be positive only after a scalar shift
which may diverge as the regularization disappears. -/
theorem positive_evolution (L M : Op X) (q : A → Vec X)
    (hb : ∀ d : ℝ, 0 < d → ∃ c : ℝ,
      Preserves q (realMap L + d • realMap M + c • (1 : Vec X →L[ℝ] Vec X)))
    {t : ℝ} (ht : 0 ≤ t) (f : Vec X →ₗ[ℝ] ℝ) (hf : Test q f) (a : A) :
    0 ≤ f (evolution L (q a) t) := by
  let _ : NormedAlgebra ℚ (Vec X →L[ℝ] Vec X) := NormedAlgebra.restrictScalars ℚ ℝ _
  let u := fun d : ℝ => f (NormedSpace.exp (t • (realMap L + d • realMap M)) (q a))
  have hc : Continuous u := by
    have hex : Continuous (fun d : ℝ => NormedSpace.exp (t • (realMap L + d • realMap M))) :=
      exp_continuous.comp (by fun_prop)
    exact f.continuous_of_finiteDimensional.comp (hex.clm_apply continuous_const)
  have hn : 0 ≤ u 0 := by
    refine ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    obtain ⟨c,hc⟩ := hb d hd
    exact hc.shift ht f hf a
  have hz : (0:ℝ) • realMap M = 0 := by ext; simp
  unfold u at hn
  rw [hz,add_zero] at hn
  exact hn

def flow (L : Op X) (t : ℝ) : Op X where
  toFun v := evolution L v t
  map_add' v w := (NormedSpace.exp (t • realMap L)).map_add v w
  map_smul' c v := by
    have he := intertwine L L (c • LinearMap.id)
      (fun y => by simp) v t
    exact he.symm

@[simp] theorem flow_apply (L : Op X) (t : ℝ) (v : Vec X) :
    flow L t v = evolution L v t := rfl

theorem evolves_right (L : Op X) (v : Vec X) (t : ℝ) :
    HasDerivAt (evolution L v) (evolution L (L v) t) t := by
  have he := intertwine L L L (fun _ => rfl) v t
  rw [← he]
  apply evolves

end Gacs.Readout
