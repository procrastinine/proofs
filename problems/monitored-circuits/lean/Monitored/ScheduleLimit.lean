module

public import Monitored.Radial

/-!
# Equivalence of ensembles for summable pivotal bounds

The same estimate applies to an arbitrary function of several
crossings if the joint pivotality bound holds for this function.
There is no independence assumption on the crossings.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

open Filter Topology

theorem row_average {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {K : ℕ} (hK : 0 < K) :
    Tendsto (fun N : ℕ => (∑ h ∈ range (K*N), a h) / (N:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => K * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hK) tendsto_id
  have hh := (ha.cesaro.comp ht).const_mul (K:ℝ)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, Nat.cast_mul]
  have hc : (K:ℝ) ≠ 0 := by positivity
  field_simp

theorem tail_limit {b : ℕ → ℝ} (hb : ∀ h, 0 ≤ b h) (hs : Summable b) :
    Tendsto (fun r => ∑' i, tailCost b r i) atTop (𝓝 0) := by
  have he := tendsto_tsum_of_dominated_convergence
    (f := tailCost b) (g := fun _ => 0) hs
    (fun i => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop i] with r hr
      simp [tailCost, not_lt.mpr hr]))
    (Eventually.of_forall fun r i => by
      simp only [tailCost, Real.norm_eq_abs]
      split <;> simp [abs_of_nonneg (hb _), hb])
  simpa using he

theorem expense_limit {a b : ℕ → ℝ} (ha : ∀ h, 0 ≤ a h) (hb : ∀ h, 0 ≤ b h)
    (ha' : Tendsto a atTop (𝓝 0)) (hb' : Summable b) {K : ℕ} (hK : 0 < K) :
    ∃ r, ∀ᶠ N : ℕ in atTop, ∀ t ≤ K*N, expense a b r N t ≤ 1 := by
  have htail : Tendsto (fun r => exp 1 * (6 * ∑' i, tailCost b r i)) atTop (𝓝 0) := by
    simpa using ((tail_limit hb hb').const_mul 6).const_mul (exp 1)
  obtain ⟨r,hr⟩ := (htail.eventually_lt_const (show (0:ℝ) < 1 / 2 by norm_num)).exists
  let c := 2 * a 0 + 6 * headCost a r
  have h₀ : 0 ≤ headCost a r := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ha _)
  have hc : 0 ≤ c := add_nonneg (mul_nonneg (by norm_num) (ha 0)) (mul_nonneg (by norm_num) h₀)
  have hhead : Tendsto (fun N : ℕ => exp 1 * (c * ((∑ i ∈ range (K*N), a i) / N)))
      atTop (𝓝 0) := by
    simpa using ((row_average ha' hK).const_mul c).const_mul (exp 1)
  have ht (i : ℕ) : 0 ≤ tailCost b r i := by unfold tailCost; split <;> simp [hb]
  have hts : Summable (tailCost b r) := hb'.of_nonneg_of_le ht (fun i => by
    unfold tailCost; split <;> simp [hb])
  refine ⟨r, ?_⟩
  filter_upwards [hhead.eventually_lt_const (show (0:ℝ) < 1 / 2 by norm_num)] with N hn
  intro t h
  unfold expense
  rw [mul_add]
  apply le_trans _ (show (1:ℝ)/2 + 1/2 ≤ 1 by norm_num)
  refine add_le_add (le_trans ?_ hn.le) (le_trans ?_ hr.le)
  · change exp 1 * (c * _) ≤ _
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ hc
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => ha i)
  · gcongr
    exact hts.sum_le_tsum (range t) (fun _ _ => ht _)

namespace Decay

def bound (p : Decay) (m K N : ℕ) :=
  exp (K * exp 1 * (3 * ((N:ℝ)*p.q N)^2 + p.mass m 0 * (N*p.q N))) - 1

theorem bound_limit (p : Decay) (m K : ℕ) :
    Tendsto (p.bound m K) atTop (𝓝 0) := by
  have h := (((p.linear_limit.pow 2).const_mul 3).add
    (p.linear_limit.const_mul (p.mass m 0))).const_mul (K * exp 1)
  have he := ((Real.continuous_exp.tendsto _).comp h).sub_const 1
  simp only [Function.comp_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, exp_zero, sub_self] at he
  exact he

variable {E : Type*} [DecidableEq E]

theorem compare (p : Decay) (m : ℕ) {K : ℕ} (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ (s : Finset E), s.card = N →
      ∀ (d : E → E → ℕ), multiplicity d s m →
      ∀ (L : List (Layer s)), L.length ≤ K*N →
      ∀ (f : Config E → ℝ), (∀ x, |f x| ≤ 1) →
      (∀ l ∈ patterns s L.length, influence L l f ≤ armWeight (p.kernel d) (p.q N) l) →
      |scheduled L f - product L f| ≤ p.bound m K N := by
  obtain ⟨r,hr⟩ := expense_limit (p.mass_nonneg m) (p.energy_nonneg m)
    (p.mass_limit m) (p.summable_energy m) hK
  filter_upwards [hr, eventually_gt_atTop 0] with n hn hp
  intro s hs d hd L hL f hf hJ
  subst n
  apply (arm_schedule hp (fun _ _ _ => p.pos _) (p.pos _)
    (p.mass_nonneg m) (p.energy_nonneg m)
    (p.mass_bound m d hd) (p.energy_bound m d hd)
    (hn L.length hL) hf hJ).trans
  unfold bound
  apply sub_le_sub _ le_rfl
  rw [Real.exp_le_exp]
  have hpos := p.pos s.card
  have hpos' := p.mass_nonneg m 0
  calc
    _ ≤ ((K*s.card:ℕ) : ℝ) * exp 1 *
        (3 * s.card * p.q s.card ^ 2 + p.mass m 0 * p.q s.card) := by gcongr
    _ = _ := by push_cast; ring

/-- The distance function only needs bounded multiplicity on each row.
The schedules can have different types of budget at different heights. -/
theorem equivalent (p : Decay) (m : ℕ) {K : ℕ} (hK : 0 < K)
    (s : ℕ → Finset E) (d : ℕ → E → E → ℕ)
    (L : (n : ℕ) → List (Layer (s n))) (f : ℕ → Config E → ℝ)
    (hs : ∀ᶠ n in atTop, (s n).card = n)
    (hd : ∀ᶠ n in atTop, multiplicity (d n) (s n) m)
    (hL : ∀ᶠ n in atTop, (L n).length ≤ K*n)
    (hf : ∀ᶠ n in atTop, ∀ x, |f n x| ≤ 1)
    (hJ : ∀ᶠ n in atTop, ∀ l ∈ patterns (s n) (L n).length,
      influence (L n) l (f n) ≤ armWeight (p.kernel (d n)) (p.q n) l) :
    Tendsto (fun n => scheduled (L n) (f n) - product (L n) (f n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (p.bound_limit m K)
    (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [p.compare (E := E) m hK, hs, hd, hL, hf, hJ] with n hc h₁ h₂ h₃ h₄ h₅
  exact hc (s n) h₁ (d n) h₂ (L n) h₃ (f n) h₄ h₅

end Decay

end Monitored.Row
