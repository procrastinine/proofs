module

public import Quench.Potts.Twist.Heat
public import Quench.Potts.Twist.Torus
public import Quench.Potts.RingEnergy

/-!
# The untwisted ground energy bounds every twisted sector

The finite-cluster comparison holds on each time mesh. The product
limit gives the same comparison for heat traces with identical energy
origins. A positive eigenvector of the twisted transfer then yields a
quadratic-form estimate for the full Hamiltonian.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Twist

open Matrix Filter Topology

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  (D : Twist J C)

omit [DecidableEq J] in
theorem T_pos {r : ℝ} (h : 0 < r) (b a : J → C) : 0 < D.T r b a := by
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  exact prod_pos fun i _ => mul_pos (add_pos_of_nonneg_of_pos (δ_nonneg _ _) h)
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hq h.le) (δ_nonneg _ _)))

theorem G_nonneg (b a : J → C) : 0 ≤ D.G b a := by
  rw [G_apply]
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  exact sum_nonneg fun i _ => add_nonneg (prod_nonneg (fun _ _ => δ_nonneg _ _))
    (mul_nonneg (mul_nonneg hq (δ_nonneg _ _)) (δ_nonneg _ _))

theorem G_commute {r : ℝ} (hr : 0 ≤ r) : D.G * D.T r = D.T r * D.G := by
  ext b a
  have hL : HasDerivAt (fun t => (D.T t * D.T r) b a) ((D.G * D.T r) b a) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun j _ => (D.T_deriv b j).mul_const _
  have hR : HasDerivAt (fun t => (D.T r * D.T t) b a) ((D.T r * D.G) b a) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun j _ => (D.T_deriv j a).const_mul _
  have he : ∀ t ∈ Set.Ici (0 : ℝ), (D.T t * D.T r) b a = (D.T r * D.T t) b a :=
    fun t ht => by rw [D.T_commute hr ht]
  have h := (hR.hasDerivWithinAt.congr he (he 0 le_rfl)).derivWithin (uniqueDiffWithinAt_Ici 0)
  exact (hL.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans h

theorem heat_add (E t u : ℝ) : D.heat E (t+u) = D.heat E t * D.heat E u := by
  unfold heat
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_right u).smul_left t)]

variable [Nonempty C]

theorem heat_twist_le (h : Equiv.Perm C) (E : ℝ) {t : ℝ} (ht : 0 < t) :
    trace (relabel J h * D.heat E t) ≤ trace (Potts.heat (C := C) D.next E t) := by
  rw [← plain_heat]
  refine le_of_tendsto_of_tendsto
    (Heat.trace_limit ((D.heat_limit E t).const_mul (relabel J h)))
    (Heat.trace_limit ((plain C D.next).heat_limit E t)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  rw [Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, plain_T]
  exact mul_le_mul_of_nonneg_left (Torus.trace_le D h n (by positivity)) (Real.exp_pos _).le

theorem heat_trace_le (E : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    trace (D.heat E t) ≤ trace (Potts.heat (C := C) D.next E t) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [heat, Potts.heat]
  simpa only [relabel_one, one_mul] using D.heat_twist_le 1 E h

theorem trace_unshifted {t : ℝ} (ht : 0 ≤ t) :
    trace (NormedSpace.exp ((-t) • D.H)) ≤
      trace (NormedSpace.exp ((-t) • Potts.H (C := C) D.next)) := by
  rw [← D.heat_unshifted, ← Potts.heat_unshifted]
  exact D.heat_trace_le 0 ht

theorem eigen_le (Ω : Vacuum D.next C) {x : (J → C) → ℝ} (hx : ∀ i, 0 < x i)
    {c : ℝ} (he : D.G *ᵥ x = c • x) : c ≤ Ω.value (Potts.G D.next) := by
  have hn : 0 < x ⬝ᵥ x := sum_pos (fun i _ => mul_pos (hx i) (hx i)) univ_nonempty
  let E : ℝ := 2 * Fintype.card J
  have hl (t : ℝ) : Real.exp (t * c) ≤ trace (D.heat E t) := by
    have h := Heat.trace_controls_vector (D.heat E (t/2)) x
    have hz : D.heat E (t/2) *ᵥ x = Real.exp (t/2 * c) • x := Heat.exp_eigen he _
    rw [D.heat_symm, ← D.heat_add, add_halves, hz, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Real.exp_add, ← add_mul, add_halves] at h
    exact (mul_le_mul_iff_left₀ hn).mp h
  apply exp_rate (show 0 < (Fintype.card (J → C) : ℝ) by positivity)
  exact fun t ht => (hl t).trans ((D.heat_trace_le E ht).trans (Ω.trace_upper ht))

/-- Every energy in the twisted sector lies above the untwisted
ground energy. The inequality is uniform over all spatial links. -/
theorem ground (Ω : Vacuum D.next C) (y : (J → C) → ℝ) :
    Ω.energy * (y ⬝ᵥ y) ≤ y ⬝ᵥ (D.H *ᵥ y) := by
  obtain ⟨x,a,hx,_,he⟩ := Perron.exists_positive (D.T_pos one_pos)
  obtain ⟨c,hc⟩ := Perron.commute (D.T_pos one_pos) hx he (D.G_commute zero_le_one).symm
  have hgt : D.Gᵀ = D.G := by
    rw [G, transpose_sub, transpose_smul, transpose_one, D.H_transpose]
  have h := Perron.form_bound D.G_nonneg hx hc (by rw [hgt, hc]) y
  have hh := mul_le_mul_of_nonneg_right (D.eigen_le Ω hx hc)
    (show 0 ≤ y ⬝ᵥ y from sum_nonneg fun i _ => mul_self_nonneg (y i))
  conv_lhs at h => rw [G, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  unfold Vacuum.energy
  linarith

end Quench.Potts.Twist
