import Kpz.ThermalTransport.Equilibrium

/-!
# Momentum waves of equilibrium observables

A finite wave is the usual Fourier sum on an interval. Dividing its
pairing by the number of sites gives a Fejér sum, hence the momentum
pairing in the limit. This proves positive definiteness even at an
individual momentum where the static spectral mass may vanish.
-/

noncomputable section

open Filter MeasureTheory Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {a b : H}

/-- Fourier sum of the translates on the interval $[0,N)$. -/
def wave (a : H) (k : ℝ) (N : ℕ) : H :=
  ∑ n ∈ Finset.range N, ph k n • E.T n a

theorem lag_sum (g : ℤ → ℂ) (N : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, g ((j:ℤ)-i) =
      ∑' m : ℤ, (cN N m : ℂ) * g m := by
  let s := Finset.range N ×ˢ Finset.range N
  let d (p : ℕ × ℕ) := (p.2 : ℤ) - p.1
  rw [← Finset.sum_product' (Finset.range N) (Finset.range N) (fun i j => g ((j:ℤ)-i))]
  calc
    _ = ∑' m : ℤ, ∑ p ∈ s, if d p = m then g m else 0 := by
      rw [Summable.tsum_finsetSum (fun p _ => summable_of_ne_finset_zero
        (s := {d p}) (fun m hm => ite_eq_right (fun h => hm (by simp [h]))))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [tsum_eq_single (d p) (fun m hm => ite_eq_right (Ne.symm hm)), ite_eq_left rfl]
    _ = _ := by
      refine tsum_congr fun m => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl

theorem wave_pairing (a b : H) (k t : ℝ) (N : ℕ) :
    ⟪E.wave a k N,E.U t (E.wave b k N)⟫_ℂ =
      ∑' m : ℤ, (cN N m : ℂ) * (ph k m * ⟪a,E.T m (E.U t b)⟫_ℂ) := by
  rw [← lag_sum (fun m => ph k m * ⟪a,E.T m (E.U t b)⟫_ℂ)]
  unfold wave
  rw [sum_inner]
  simp only [map_sum, inner_sum, map_smul, inner_smul_left,
    inner_smul_right, ← E.commute, E.inner_T, E.add, ← ph_neg, ← mul_assoc, ← ph_add,
    sub_eq_neg_add, add_comm]

/-- Summability of one sequence of pairings is sufficient, even when
one vector comes from a nonlocal row acting on the physical space. -/
theorem wave_limit_of_summable (k t : ℝ)
    (hs : Summable (fun m => ph k m * ⟪a,E.T m (E.U t b)⟫_ℂ)) :
    Tendsto (fun N : ℕ => ⟪E.wave a k N,E.U t (E.wave b k N)⟫_ℂ / N)
      atTop (𝓝 (E.phi a b k t)) := by
  let g (m : ℤ) := ph k m * ⟪a,E.T m (E.U t b)⟫_ℂ
  have h : Tendsto (fun N : ℕ => ∑' m : ℤ, ((cN N m / N : ℝ) : ℂ) * g m)
      atTop (𝓝 (∑' m, g m)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m => ‖g m‖)
      hs.norm (fun m => ?_) (Eventually.of_forall fun N m => ?_)
    · simpa using ((Complex.continuous_ofReal.tendsto _).comp (tendsto_cN m)).mul_const (g m)
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst N; simp
      · rw [div_le_one (by exact_mod_cast hN)]
        exact_mod_cast cN_le N m
  apply h.congr'
  filter_upwards with N
  rw [E.wave_pairing,div_eq_mul_inv,← tsum_mul_right]
  refine tsum_congr fun m => ?_
  dsimp only [g]
  push_cast
  ring

/-- Convergence holds for each fixed momentum and each pair of local
observables, including pairs separated in time. -/
theorem wave_limit (ha : a ∈ E.core) (hb : b ∈ E.core) (k t : ℝ) :
    Tendsto (fun N : ℕ => ⟪E.wave a k N,E.U t (E.wave b k N)⟫_ℂ / N)
      atTop (𝓝 (E.phi a b k t)) :=
  E.wave_limit_of_summable k t (E.summable_phi ha hb k t)

/-- Positive definiteness in time of the momentum autocorrelation. -/
theorem phi_posdef (ha : a ∈ E.core) (k : ℝ) : Inputs.IsPosDef (E.phi a a k) := by
  intro n z t
  let v (N : ℕ) := E.wave a k N
  let w (N : ℕ) : H := ∑ i, z i • E.U (t i) (v N)
  have ht : Tendsto (fun N : ℕ => ((‖w N‖^2 / N : ℝ) : ℂ)) atTop
      (𝓝 (∑ i, ∑ j, z i * conj (z j) * E.phi a a k (t i - t j))) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ =>
      tendsto_finsetSum Finset.univ (fun j _ =>
        (E.wave_limit ha ha k (t i - t j)).const_mul (z i * conj (z j))))
    apply h.congr'
    filter_upwards with N
    have hw : ((‖w N‖^2 : ℝ) : ℂ) = ⟪w N,w N⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [Complex.ofReal_div, hw]
    unfold w
    rw [sum_inner, Finset.sum_div]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, E.inner_U, Finset.sum_div]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hU : E.U (-t j) (E.U (t i) (v N)) = E.U (t i - t j) (v N) := by
      rw [sub_eq_neg_add,E.group.add]; rfl
    rw [hU]; dsimp only [v]; push_cast; ring
  constructor
  · refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp ht) (fun N => ?_)
    simp only [Function.comp_apply,Complex.ofReal_re]
    positivity
  · exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ht)
      (by simp only [Function.comp_def,Complex.ofReal_im]; exact tendsto_const_nhds)

end Kpz.ThermalTransport.Equilibrium
