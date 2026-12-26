import Kpz.Singlet.HiddenLower

/-!
# The transferred hidden charge as a finite sum of ballistic stripes

The hidden charge transferred through a bond up to time `t` is, up to an error `ε √t` in the trace
norm, a finite sum of stripes: the translates of a local operator `b_j` over the sites between `0`
and `w_j t` (`exists_stripes`). The velocities `w_j` and the operators `b_j` depend on `ε` and not on
the time.

* `exists_steps`: for a bounded self-adjoint `A` on a Hilbert space, `(e^{iξA} - 1) x` is a finite sum
  `Σ_j (e^{iξw_j} - 1) p_j` up to an error `δ |ξ|`, with orthogonal vectors `p_j` (projections of `x`
  onto short spectral intervals).
* `stripe m b`: the signed sum of the translates of `b` over the sites between `0` and `m`; its
  lattice derivative is `𝖲^m b - b` (`stripe_sub`).
* `norm_sq_hidN_add_stripes`: the Plancherel formula for the difference of the two charges.
-/

noncomputable section

open Filter Topology MeasureTheory Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.Inputs
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

/-! ### Finitely many spectral steps -/

section Steps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {V : ℝ → E →L[ℂ] E} {P : Set ℝ → E →L[ℂ] E}

/-- The phase `e^{iξw}`. -/
def phase (ξ w : ℝ) : ℂ := Complex.exp ((ξ * w : ℝ) * Complex.I)

lemma norm_phase (ξ w : ℝ) : ‖phase ξ w‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma norm_phase_sub_one_le (ξ w : ℝ) : ‖phase ξ w - 1‖ ≤ |ξ| * |w| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ξ * w)
  rw [Real.norm_eq_abs, abs_mul] at h
  rwa [phase, mul_comm]

lemma norm_phase_sub_one_le_two (ξ w : ℝ) : ‖phase ξ w - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_phase, norm_one]; norm_num

lemma norm_V_sub_phase_sq (hS : SpecRes V P) (hV : UGroup V) (t w : ℝ) (u : E) :
    ‖V t u - phase t w • u‖ ^ 2 = ∫ ω, (2 - 2 * Real.cos ((ω - w) * t)) ∂(hS.sm u) := by
  have h1 : (⟪V t u, phase t w • u⟫_ℂ).re = ∫ ω, Real.cos ((ω - w) * t) ∂(hS.sm u) := by
    have h2 : (starRingEnd ℂ) ⟪V t u, phase t w • u⟫_ℂ =
        ∫ ω, Complex.exp (((ω - w) * t : ℝ) * Complex.I) ∂(hS.sm u) := by
      rw [inner_smul_right, map_mul, inner_conj_symm, ← hS.charFun_sm, charFun_apply_real,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    have h3 := congrArg Complex.re h2
    rw [Complex.conj_re] at h3
    rw [h3, ← RCLike.re_eq_complex_re, ← integral_re]
    · exact integral_congr_ae (ae_of_all _ fun ω => Complex.exp_ofReal_mul_I_re _)
    · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
  have hi : Integrable (fun ω : ℝ => Real.cos ((ω - w) * t)) (hS.sm u) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, h1, ugroup_norm hV, norm_smul, norm_phase,
    one_mul, integral_sub (integrable_const _) (hi.const_mul 2), integral_const, integral_const_mul,
    hS.sm_real_univ, smul_eq_mul]
  ring

/-- On a short spectral interval the group acts almost as a phase. -/
lemma norm_V_proj_sub_phase_le (hS : SpecRes V P) (hV : UGroup V) {A : Set ℝ} (hA : MeasurableSet A)
    {w b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ ω ∈ A, |ω - w| ≤ b) (t : ℝ) (v : E) :
    ‖V t (P A v) - phase t w • P A v‖ ≤ |t| * b * ‖P A v‖ := by
  have hsq : ‖V t (P A v) - phase t w • P A v‖ ^ 2 ≤ (|t| * b * ‖P A v‖) ^ 2 := by
    rw [norm_V_sub_phase_sq hS hV, hS.sm_proj hA]
    have hle : ∀ᵐ ω ∂((hS.sm v).restrict A), 2 - 2 * Real.cos ((ω - w) * t) ≤ (|t| * b) ^ 2 := by
      rw [ae_restrict_iff' hA]
      refine Eventually.of_forall fun ω hω => ?_
      have h1 := Real.one_sub_sq_div_two_le_cos (x := (ω - w) * t)
      have h2 : ((ω - w) * t) ^ 2 ≤ (|t| * b) ^ 2 := by
        rw [← sq_abs ((ω - w) * t), abs_mul, mul_comm]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hb ω hω) (abs_nonneg t)) 2
      linarith
    have hint : Integrable (fun ω : ℝ => 2 - 2 * Real.cos ((ω - w) * t)) ((hS.sm v).restrict A) :=
      (integrable_const (4 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (by linarith [Real.cos_le_one ((ω - w) * t)])]
        linarith [Real.neg_one_le_cos ((ω - w) * t)])
    refine (integral_mono_ae hint (integrable_const _) hle).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ,
      Set.univ_inter, hS.sm_real v hA]
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Linear combinations of orthogonal vectors. -/
lemma norm_sq_sum_smul {p : ℕ → E} (hp : ∀ i j, i ≠ j → ⟪p i, p j⟫_ℂ = 0) (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ j ∈ s, c j • p j‖ ^ 2 = ∑ j ∈ s, ‖c j‖ ^ 2 * ‖p j‖ ^ 2 := by
  have h : ⟪∑ j ∈ s, c j • p j, ∑ j ∈ s, c j • p j⟫_ℂ = ((∑ j ∈ s, ‖c j‖ ^ 2 * ‖p j‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi fun j _ hj => by
      rw [inner_smul_left, inner_smul_right, hp i j hj.symm, mul_zero, mul_zero]]
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← mul_assoc, Complex.conj_mul']
    push_cast; rfl
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by push_cast at h ⊢; exact h)

/-- The spectral projections of a bounded operator vanish outside `[-‖A‖, ‖A‖]`. -/
lemma proj_compl_eq_zero {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hS : SpecRes (expOp A) P) (x : E)
    {B : ℝ} (hB : ‖A‖ < B) : P (Set.Ioc (-B) B)ᶜ x = 0 := by
  have hB0 : 0 < B := (norm_nonneg A).trans_lt hB
  have hm : MeasurableSet (Set.Ioc (-B) B)ᶜ := measurableSet_Ioc.compl
  obtain ⟨q, hq⟩ : ∃ q, q = P (Set.Ioc (-B) B)ᶜ x := ⟨_, rfl⟩
  rw [← hq]
  obtain ⟨hi, hle⟩ := integral_sq_sm_le hA hS q
  have h1 : B ^ 2 * ‖q‖ ^ 2 ≤ ∫ w, w ^ 2 ∂(hS.sm q) := by
    have h2 : ∀ᵐ w ∂(hS.sm q), B ^ 2 ≤ w ^ 2 := by
      rw [hq, hS.sm_proj hm, ae_restrict_iff' hm]
      refine Eventually.of_forall fun w hw => ?_
      have h3 : B ≤ |w| := by
        by_contra h
        rw [not_le, abs_lt] at h
        exact hw ⟨h.1, h.2.le⟩
      rw [← sq_abs w]
      exact pow_le_pow_left₀ hB0.le h3 2
    have h4 := integral_mono_ae (integrable_const (B ^ 2)) hi h2
    rwa [integral_const, hS.sm_real_univ, smul_eq_mul, mul_comm] at h4
  have h5 : ‖A q‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖q‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm q) 2
  have h6 : ‖A‖ ^ 2 < B ^ 2 := pow_lt_pow_left₀ hB (norm_nonneg _) two_ne_zero
  have h7 : ‖q‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖q‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (sq_nonneg _)))

/-- **Finitely many spectral steps**: `(e^{iξA} - 1) x = Σ_j (e^{iξw_j} - 1) p_j + O(δ |ξ|)`. -/
theorem exists_steps {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (hS : SpecRes (expOp A) P) (x : E)
    {δ : ℝ} (hδ : 0 < δ) : ∃ (J : ℕ) (w : ℕ → ℝ) (p : ℕ → E), (∀ j ∈ Finset.range J, |w j| ≤ ‖A‖ + 1) ∧
      (∀ c : ℕ → ℂ, (∀ j, ‖c j‖ ≤ 2) → ‖∑ j ∈ Finset.range J, c j • p j‖ ≤ 2 * ‖x‖) ∧
      ∀ ξ, ‖(expOp A ξ x - x) - ∑ j ∈ Finset.range J, (phase ξ (w j) - 1) • p j‖ ≤ δ * |ξ| := by
  have hV := uGroup_expOp hA
  obtain ⟨B, hBdef⟩ : ∃ B, B = ‖A‖ + 1 := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hBdef]; positivity
  have hq : P (Set.Ioc (-B) B)ᶜ x = 0 := proj_compl_eq_zero hA hS x (by rw [hBdef]; linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * B * ‖x‖ / δ) ^ 2)
  have hN0 : 0 < (N : ℝ) := (sq_nonneg _).trans_lt hN
  obtain ⟨h, hh⟩ : ∃ h, h = 2 * B / N := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  obtain ⟨I, hI⟩ : ∃ I : ℕ → Set ℝ, I = fun j : ℕ => Set.Ioc (-B + h * j) (-B + h * (j + 1)) := ⟨_, rfl⟩
  have hIm : ∀ j, MeasurableSet (I j) := fun j => by rw [hI]; exact measurableSet_Ioc
  have hdisj : ∀ i j, i ≠ j → I i ∩ I j = ∅ := by
    have key : ∀ i j : ℕ, i < j → I i ∩ I j = ∅ := by
      intro i j hij
      rw [hI]
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      have h2 := hy.1.2
      have h3 := hy.2.1
      nlinarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1
    · rw [Set.inter_comm]; exact key j i h1
  obtain ⟨p, hp⟩ : ∃ p : ℕ → E, p = fun j => P (I j) x := ⟨_, rfl⟩
  have horth : ∀ i j, i ≠ j → ⟪p i, p j⟫_ℂ = 0 := fun i j hij => by
    rw [hp]
    change ⟪P (I i) x, P (I j) x⟫_ℂ = 0
    rw [hS.inner_proj_left (hIm i), ← _root_.mul_apply_eq_comp, ← hS.inter _ _ (hIm i) (hIm j),
      hdisj i j hij, hS.empty]
    simp
  have hsum : ∀ n : ℕ, P (Set.Ioc (-B) (-B + h * n)) = ∑ j ∈ Finset.range n, P (I j) := by
    intro n
    induction n with
    | zero => simp [hS.empty]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, ← hS.union measurableSet_Ioc (hIm n)]
      · congr 1
        rw [hI]
        push_cast
        exact (Set.Ioc_union_Ioc_eq_Ioc (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
          (by nlinarith)).symm
      · rw [hI, Set.disjoint_left]
        intro y hy hy'
        exact absurd hy.2 (not_le.2 hy'.1)
  have hN' : -B + h * N = B := by rw [hh]; field_simp; ring
  have hdec : x = ∑ j ∈ Finset.range N, p j + P (Set.Ioc (-B) B)ᶜ x := by
    have h1 := hS.union (measurableSet_Ioc (a := -B) (b := B)) measurableSet_Ioc.compl
      disjoint_compl_right
    rw [Set.union_compl_self, hS.univ] at h1
    have h2 := hsum N
    rw [hN'] at h2
    have h3 := congrArg (fun T : E →L[ℂ] E => T x) h1
    simp only [one_apply_eq_self, _root_.add_apply] at h3
    rw [h2, _root_.sum_apply] at h3
    rw [hp]; exact h3
  have hsq : ∑ j ∈ Finset.range N, ‖p j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 := norm_sq_sum_smul horth (Finset.range N) fun _ => 1
    simp only [one_smul, norm_one, one_pow, one_mul] at h1
    rw [← h1]
    have h2 := hsum N
    rw [hN'] at h2
    have h3 : ∑ j ∈ Finset.range N, p j = P (Set.Ioc (-B) B) x := by
      rw [h2, _root_.sum_apply, hp]
    rw [h3]
    exact pow_le_pow_left₀ (norm_nonneg _) (hS.norm_le measurableSet_Ioc x) 2
  refine ⟨N, fun j => -B + h * j, p, fun j hj => ?_, fun c hc => ?_, fun ξ => ?_⟩
  · have h1 : (j : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hj).le
    have h2 := mul_le_mul_of_nonneg_left h1 hh0.le
    have h3 : 0 ≤ h * j := by positivity
    rw [← hBdef, abs_le]
    constructor <;> linarith
  · have h1 : ‖∑ j ∈ Finset.range N, c j • p j‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
      rw [norm_sq_sum_smul horth, mul_pow]
      calc ∑ j ∈ Finset.range N, ‖c j‖ ^ 2 * ‖p j‖ ^ 2
          ≤ ∑ j ∈ Finset.range N, 2 ^ 2 * ‖p j‖ ^ 2 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc j) 2) (sq_nonneg _)
        _ ≤ 2 ^ 2 * ‖x‖ ^ 2 := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsq (by norm_num)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  · rw [hq, add_zero] at hdec
    have e : (expOp A ξ x - x) - ∑ j ∈ Finset.range N, (phase ξ (-B + h * j) - 1) • p j =
        ∑ j ∈ Finset.range N, (expOp A ξ (p j) - phase ξ (-B + h * j) • p j) := by
      conv_lhs => rw [hdec]
      rw [map_sum]
      simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
      abel
    rw [e]
    have b2 : ‖∑ j ∈ Finset.range N, (expOp A ξ (p j) - phase ξ (-B + h * j) • p j)‖ ≤
        δ / 2 * |ξ| := by
      have h1 : ∀ j ∈ Finset.range N, ‖expOp A ξ (p j) - phase ξ (-B + h * j) • p j‖ ≤
          |ξ| * h * ‖p j‖ := fun j _ => by
        rw [hp]
        refine norm_V_proj_sub_phase_le hS hV (hIm j) hh0.le (fun ω hω => ?_) ξ x
        rw [hI] at hω
        rw [abs_of_nonneg (by linarith [hω.1])]
        have := hω.2
        linarith
      have h2 : (∑ j ∈ Finset.range N, ‖p j‖) ^ 2 ≤ N * ‖x‖ ^ 2 := by
        have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun j => ‖p j‖)
        rw [Finset.card_range] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left hsq hN0.le)
      have h4 : h * ∑ j ∈ Finset.range N, ‖p j‖ ≤ δ / 2 := by
        refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
        rw [mul_pow]
        calc h ^ 2 * (∑ j ∈ Finset.range N, ‖p j‖) ^ 2 ≤ h ^ 2 * (N * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = (4 * B * ‖x‖ / δ) ^ 2 * (δ / 2) ^ 2 / N := by rw [hh]; field_simp; ring
          _ ≤ N * (δ / 2) ^ 2 / N := by gcongr
          _ = (δ / 2) ^ 2 := by field_simp
      calc _ ≤ ∑ j ∈ Finset.range N, |ξ| * h * ‖p j‖ := norm_sum_le_of_le _ h1
        _ = |ξ| * (h * ∑ j ∈ Finset.range N, ‖p j‖) := by rw [← Finset.mul_sum, mul_assoc]
        _ ≤ |ξ| * (δ / 2) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = _ := mul_comm _ _
    refine b2.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

end Steps

/-! ### Stripes -/

section Stripe

variable {d : ℕ} [NeZero d]

private lemma sub_one_smul {G : Type*} [AddCommGroup G] [Module ℂ G] (c : ℂ) (x : G) :
    (c - 1) • x = c • x - x := by rw [sub_smul, one_smul]

private lemma norm_smul_sub_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (c : ℂ) (x y : G) :
    ‖c • x - c • y‖ = ‖c‖ * ‖x - y‖ := by rw [← smul_sub, norm_smul]

private lemma neg_sub_eq_neg_add {G : Type*} [AddCommGroup G] (x y : G) : -(x - y) = -x + y := by abel

/-- The signed sum of the translates of `b` over the sites between `0` and `m`. -/
def stripe (m : ℤ) (b : Hs d) : Hs d :=
  ∑ l ∈ Finset.Ioc 0 m, Sh l b - ∑ l ∈ Finset.Ioc m 0, Sh l b

lemma stripe_mem_H0 (m : ℤ) {b : Hs d} (hb : b ∈ H0) : stripe m b ∈ H0 :=
  Submodule.sub_mem _ (Submodule.sum_mem _ fun l _ => Sh_mem_H0 l hb)
    (Submodule.sum_mem _ fun l _ => Sh_mem_H0 l hb)

private lemma sum_Ioc_sub (n : ℕ) (a : ℤ) (f : ℤ → Hs d) :
    ∑ l ∈ Finset.Ioc a (a + n), f l - ∑ l ∈ Finset.Ioc a (a + n), f (l - 1) = f (a + n) - f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Finset.Ioc a (a + (n + 1 : ℕ)) = insert (a + (n + 1 : ℕ)) (Finset.Ioc a (a + n)) := by
      ext l; simp only [Finset.mem_Ioc, Finset.mem_insert]; push_cast; omega
    have h' : a + ((n + 1 : ℕ) : ℤ) ∉ Finset.Ioc a (a + n) := by
      simp only [Finset.mem_Ioc]; push_cast; omega
    rw [h, Finset.sum_insert h', Finset.sum_insert h',
      show a + ((n + 1 : ℕ) : ℤ) - 1 = a + n by push_cast; ring, ← sub_eq_zero]
    rw [← sub_eq_zero] at ih
    rw [← ih]; abel

/-- The lattice derivative of a stripe consists of its two ends. -/
lemma stripe_sub (m : ℤ) (b : Hs d) : stripe m b - Sh (-1) (stripe m b) = Sh m b - b := by
  have e : ∀ s : Finset ℤ, Sh (-1) (∑ l ∈ s, Sh l b) = ∑ l ∈ s, Sh (l - 1) b := fun s => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Sh_add, show -1 + l = l - 1 by ring]
  rw [stripe, map_sub, e, e]
  rcases le_total 0 m with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have h1 := sum_Ioc_sub n 0 fun l => Sh l b
    rw [zero_add, Sh_zero] at h1
    rw [Finset.Ioc_eq_empty (by simp : ¬((n : ℤ) < 0)), Finset.sum_empty, Finset.sum_empty, sub_zero, sub_zero]
    exact h1
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have h1 := sum_Ioc_sub n m fun l => Sh l b
    rw [show m + (n : ℤ) = 0 by omega, Sh_zero] at h1
    rw [Finset.Ioc_eq_empty (by omega : ¬(0 < m)), Finset.sum_empty, Finset.sum_empty, zero_sub, zero_sub,
      ← neg_sub b, ← h1]
    abel

end Stripe

/-! ### The Plancherel formula for the difference -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma toLp_diff (J : ℕ) (g : C(TT, E)) (m : ℕ → ℤ) (b : ℕ → E) (a : E) :
    ContinuousMap.toLp 2 muT ℂ g - WK 0 a - ∑ j ∈ Finset.range J, (WK (m j) (b j) - WK 0 (b j)) =
      ContinuousMap.toLp 2 muT ℂ (g - ∑ j ∈ Finset.range J, (fmono (m j) (b j) - fmono 0 (b j))) -
        WK 0 a := by
  simp only [WK_apply]
  rw [map_sub, map_sum, sub_right_comm]
  simp only [map_sub]

end Generic

section Difference

variable {d : ℕ} [NeZero d] (hd : 3 ≤ d)
include hd

/-- The fibre of the difference between the transferred hidden charge and a sum of stripes, before the
division by `1 - e^{-ik}`. -/
def stripeFib (J : ℕ) (m : ℕ → ℤ) (b : ℕ → Kf d) (t k : ℝ) : Kf d :=
  (tlB d).Uf t k (aK hd) - aK hd - ∑ j ∈ Finset.range J, (Fibre.ph k (m j) - 1) • b j

omit hd in
lemma sum_stripe_mem_H0 (J : ℕ) (m : ℕ → ℤ) (b : ℕ → Kf d) :
    ∑ j ∈ Finset.range J, stripe (m j) (b j : Hs d) ∈ H0 :=
  Submodule.sum_mem _ fun j _ => stripe_mem_H0 _ (Kf_le_H0 (b j).2)

omit hd in
private lemma fibL2_diff (J : ℕ) (x y : (H0 : Submodule ℂ (Hs d))) (z : ℕ → (H0 : Submodule ℂ (Hs d))) :
    fibL2 (x - y - ∑ j ∈ Finset.range J, z j) =
      fibL2 x - fibL2 y - ∑ j ∈ Finset.range J, fibL2 (z j) := by
  rw [map_sub, map_sub, map_sum]

omit hd in
/-- The fibres of `U_t a - a - Σ_j (𝖲^{m_j} b_j - b_j)`. -/
lemma fibL2_ends (J : ℕ) (m : ℕ → ℤ) (b : ℕ → Kf d) (a : Kf d) (t : ℝ) (f : C(TT, Kf d))
    (hf : f = UfC (tlB d) t a - ∑ j ∈ Finset.range J, (fmono (m j) (b j) - fmono 0 (b j)))
    (R : (H0 : Submodule ℂ (Hs d)))
    (hR : (R : Hs d) = ((tlB d).U t (a : Hs d) - a) -
      ∑ j ∈ Finset.range J, (Sh (m j) (b j : Hs d) - (b j : Hs d))) :
    fibL2 R = ContinuousMap.toLp 2 muT ℂ f - WK 0 a := by
  have e : R = (⟨(tlB d).U t (a : Hs d), U_mem_H0_Kf (tlB d) t a⟩ : (H0 : Submodule ℂ (Hs d))) -
        ⟨(a : Hs d), Kf_le_H0 a.2⟩ -
        ∑ j ∈ Finset.range J, ((⟨Sh (m j) (b j : Hs d), Sh_mem_H0 (m j) (Kf_le_H0 (b j).2)⟩ :
          (H0 : Submodule ℂ (Hs d))) - ⟨(b j : Hs d), Kf_le_H0 (b j).2⟩) := by
    refine Subtype.ext ?_
    rw [hR, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_sum]
    rfl
  have h1 : ∀ j, fibL2 ((⟨Sh (m j) (b j : Hs d), Sh_mem_H0 (m j) (Kf_le_H0 (b j).2)⟩ :
      (H0 : Submodule ℂ (Hs d))) - ⟨(b j : Hs d), Kf_le_H0 (b j).2⟩) = WK (m j) (b j) - WK 0 (b j) :=
    fun j => by rw [map_sub, fibL2_Sh_Kf, fibL2_Kf]
  have h2 := Finset.sum_congr (rfl : Finset.range J = Finset.range J) fun j _ => h1 j
  have h3 := fibL2_U_Kf (tlB d) t a
  have h4 := fibL2_Kf a
  rw [e, hf]
  refine ((fibL2_diff J _ _ _).trans ?_).trans (toLp_diff J _ m b a)
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) h3 h4) h2

omit hd in
private lemma add_sub_Sh (x y : Hs d) : (x + y) - Sh (-1) (x + y) = (x - Sh (-1) x) + (y - Sh (-1) y) := by
  rw [map_add]; abel

/-- The lattice derivative of the difference. -/
lemma sub_Sh_hidN_add_stripes (J : ℕ) (m : ℕ → ℤ) (b : ℕ → Kf d) (t : ℝ) :
    (hidN (d := d) t + ∑ j ∈ Finset.range J, stripe (m j) (b j : Hs d)) -
      Sh (-1) (hidN (d := d) t + ∑ j ∈ Finset.range J, stripe (m j) (b j : Hs d)) =
    -(((tlB d).U t aHid - aHid) - ∑ j ∈ Finset.range J, (Sh (m j) (b j : Hs d) - (b j : Hs d))) := by
  have h2 : ∑ j ∈ Finset.range J, stripe (m j) (b j : Hs d) -
      Sh (-1) (∑ j ∈ Finset.range J, stripe (m j) (b j : Hs d)) =
      ∑ j ∈ Finset.range J, (Sh (m j) (b j : Hs d) - (b j : Hs d)) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => stripe_sub _ _
  rw [add_sub_Sh, hidN_sub (d := d) hd t, h2]
  exact (neg_sub_eq_neg_add _ _).symm

private lemma apply_sub_aK (J : ℕ) (m : ℕ → ℤ) (b : ℕ → Kf d) (t k : ℝ) (f : C(TT, Kf d))
    (hf : f = UfC (tlB d) t (aK hd) - ∑ j ∈ Finset.range J, (fmono (m j) (b j) - fmono 0 (b j))) :
    f (k : TT) - aK hd = stripeFib hd J m b t k := by
  rw [hf, stripeFib, ContinuousMap.sub_apply, ContinuousMap.sum_apply, UfC_coe, sub_right_comm]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [ContinuousMap.sub_apply, fmono_apply, fmono_apply, fourier_zero, one_smul, fourier_coe_eq_ph]
  exact (sub_one_smul _ _).symm

private lemma norm_sq_of_key (J : ℕ) (m : ℕ → ℤ) (b : ℕ → Kf d) (t : ℝ)
    (N : (H0 : Submodule ℂ (Hs d))) (f : C(TT, Kf d))
    (hf : f = UfC (tlB d) t (aK hd) - ∑ j ∈ Finset.range J, (fmono (m j) (b j) - fmono 0 (b j)))
    (key : fibL2 N - mulF (-1) (fibL2 N) = -(ContinuousMap.toLp 2 muT ℂ f - WK 0 (aK hd))) :
    ‖(N : Hs d)‖ ^ 2 = ∫ k : ℝ, ‖stripeFib hd J m b t k‖ ^ 2 / Dk k ^ 2 ∂brillouin := by
  have hb := ae_brillouin_of_ae_muT (ae_norm_of_sub_mulF key)
  rw [← integral_norm_sq_fibL2 N, integral_muT_eq]
  refine integral_congr_ae ?_
  filter_upwards [hb, ae_brillouin_Dk] with k hk hD
  rw [norm_one_sub_fourier, apply_sub_aK hd J m b t k f hf] at hk
  rw [← hk, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hD.ne')]

/-- **The Plancherel formula for the difference of the transferred charge and the stripes.** -/
theorem norm_sq_hidN_add_stripes (J : ℕ) (m : ℕ → ℤ) (b : ℕ → Kf d) (t : ℝ) :
    ‖hidN (d := d) t + ∑ j ∈ Finset.range J, stripe (m j) (b j : Hs d)‖ ^ 2 =
      ∫ k : ℝ, ‖stripeFib hd J m b t k‖ ^ 2 / Dk k ^ 2 ∂brillouin := by
  have hmem : hidN (d := d) t + ∑ j ∈ Finset.range J, stripe (m j) (b j : Hs d) ∈ H0 :=
    Submodule.add_mem _ (hidN_mem_H0 hd t) (sum_stripe_mem_H0 J m b)
  have hsub := sub_Sh_hidN_add_stripes hd J m b t
  obtain ⟨v, hv⟩ : ∃ v, v = hidN (d := d) t + ∑ j ∈ Finset.range J, stripe (m j) (b j : Hs d) :=
    ⟨_, rfl⟩
  rw [← hv] at hmem hsub ⊢
  obtain ⟨N, hN⟩ : ∃ N : (H0 : Submodule ℂ (Hs d)), N = ⟨v, hmem⟩ := ⟨_, rfl⟩
  have hNv : v = (N : Hs d) := by rw [hN]
  rw [hNv] at hsub ⊢
  clear hN hNv hv hmem
  obtain ⟨f, hf⟩ : ∃ f : C(TT, Kf d),
      f = UfC (tlB d) t (aK hd) - ∑ j ∈ Finset.range J, (fmono (m j) (b j) - fmono 0 (b j)) := ⟨_, rfl⟩
  have key : fibL2 N - mulF (-1) (fibL2 N) = -(ContinuousMap.toLp 2 muT ℂ f - WK 0 (aK hd)) := by
    rw [← fibL2_ends J m b (aK hd) t f hf (-(N - ⟨Sh (-1) (N : Hs d), Sh_mem_H0 (-1) N.2⟩)) (by
      rw [Submodule.coe_neg, Submodule.coe_sub]
      show -((N : Hs d) - Sh (-1) (N : Hs d)) = _
      rw [hsub, neg_neg]; rfl), map_neg, neg_neg, map_sub, fibL2_Sh]
  exact norm_sq_of_key hd J m b t N f hf key

/-! ### Choice of the velocities and the operators -/

omit hd in
/-- `m ↦ e^{ikm}` at a site close to `w t`, on the scale `k = ξ/t`. -/
lemma tendsto_ph_scale (ξ w : ℝ) {m : ℝ → ℤ} (hm : ∀ t, |(m t : ℝ) - w * t| ≤ 1) :
    Tendsto (fun t => Fibre.ph (ξ / t) (m t)) atTop (𝓝 (phase ξ w)) := by
  have h1 : Tendsto (fun t => ξ / t * m t) atTop (𝓝 (ξ * w)) := by
    have h2 : Tendsto (fun t => ξ / t * ((m t : ℝ) - w * t)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => |ξ| / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht]
      exact mul_le_of_le_one_right (by positivity) (hm t)
    have h4 := h2.add_const (ξ * w)
    rw [zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp
    ring
  have h5 : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) := by fun_prop
  refine ((h5.tendsto _).comp h1).congr fun t => ?_
  simp only [Function.comp_apply, Fibre.ph]
  congr 1
  push_cast
  ring

omit hd in
/-- `|e^{ikm} - 1| ≤ |m| D_k`. -/
lemma norm_ph_sub_one_le (k : ℝ) (m : ℤ) : ‖Fibre.ph k m - 1‖ ≤ |(m : ℝ)| * Dk k := by
  have hnat : ∀ n : ℕ, ‖Fibre.ph k n - 1‖ ≤ n * Dk k := by
    intro n
    induction n with
    | zero => simp [Fibre.ph_zero]
    | succ n ih =>
      have e : Fibre.ph k ((n + 1 : ℕ) : ℤ) - 1 = Fibre.ph k n * (Fibre.ph k 1 - 1) + (Fibre.ph k n - 1) := by
        have : Fibre.ph k ((n + 1 : ℕ) : ℤ) = Fibre.ph k n * Fibre.ph k 1 := by
          unfold Fibre.ph
          rw [← Complex.exp_add]; push_cast; ring_nf
        rw [this]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Fibre.norm_ph, one_mul, norm_ph_one_sub]
      push_cast
      linarith
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · have e : Fibre.ph k (-(n : ℤ)) - 1 = -(Fibre.ph k (-(n : ℤ)) * (Fibre.ph k n - 1)) := by
      have : Fibre.ph k (-(n : ℤ)) * Fibre.ph k n = 1 := by
        unfold Fibre.ph
        rw [← Complex.exp_add]
        push_cast
        ring_nf
        exact Complex.exp_zero
      rw [mul_sub, this]; ring
    rw [e, norm_neg, norm_mul, Fibre.norm_ph, one_mul]
    simpa using hnat n

omit hd in
private lemma norm_ph_sub_one_le_two (k : ℝ) (m : ℤ) : ‖Fibre.ph k m - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Fibre.norm_ph, norm_one]; norm_num

omit hd in
/-- An integral bound for functions controlled at low and at high frequency. -/
lemma integral_low_high {G : ℝ → ℝ} {α C : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hG : Integrable fun ξ => G ξ / ξ ^ 2) (h1 : ∀ ξ, G ξ ≤ C ^ 2) (h2 : ∀ ξ, G ξ ≤ α ^ 2 * ξ ^ 2) :
    ∫ ξ, G ξ / ξ ^ 2 ≤ 2 * Real.pi * C * α := by
  have hκ : 0 < C / α := by positivity
  have hi : Integrable (fun ξ : ℝ => 2 * α ^ 2 * (1 + (ξ / (C / α)) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div hκ.ne').const_mul _
  have hle : ∀ ξ, G ξ / ξ ^ 2 ≤ 2 * α ^ 2 * (1 + (ξ / (C / α)) ^ 2)⁻¹ := by
    intro ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp; positivity
    have hξ2 : 0 < ξ ^ 2 := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ hξ2 (by positivity)]
    have e : G ξ * (1 + (ξ / (C / α)) ^ 2) = G ξ + G ξ * ξ ^ 2 * α ^ 2 / C ^ 2 := by field_simp
    have h3 : G ξ * ξ ^ 2 * α ^ 2 / C ^ 2 ≤ α ^ 2 * ξ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right (h1 ξ) (by positivity : 0 ≤ ξ ^ 2 * α ^ 2)
      linarith
    rw [e]; linarith [h2 ξ]
  refine (integral_mono hG hi hle).trans (le_of_eq ?_)
  rw [integral_const_mul, Measure.integral_comp_div (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹), integral_univ_inv_one_add_sq,
    abs_of_pos hκ, smul_eq_mul]
  field_simp

/-- **The transferred hidden charge as finitely many stripes.** For every `ε > 0` there are finitely
many velocities `w_j`, bounded uniformly in `ε`, and local operators `b_j` such that, for `m_j(t)` within one site of `w_j t`, the
charge transferred up to time `t` differs from `- Σ_j Σ_{0 < l ≤ m_j(t)} 𝖲^l b_j` by at most `ε √t`. -/
theorem exists_stripes {ε : ℝ} (hε : 0 < ε) : ∃ (J : ℕ) (w : ℕ → ℝ) (b : ℕ → Kf d),
    (∀ j ∈ Finset.range J, |w j| ≤ ‖VE (tlB d)‖ + 1) ∧ (∀ j, (b j : Hs d) ∈ Loc d) ∧ ∀ m : ℕ → ℝ → ℤ, (∀ j t, |(m j t : ℝ) - w j * t| ≤ 1) →
      ∀ᶠ t in atTop, ‖hidN (d := d) t + ∑ j ∈ Finset.range J, stripe (m j t) (b j : Hs d)‖ ≤ ε * √t := by
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * ‖aK (d := d) hd‖ + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨α, hα⟩ : ∃ α, α = ε ^ 2 / (2 * C) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  obtain ⟨J, w, p, hw, hp1, hp2⟩ := exists_steps (isSelfAdjoint_VE (tlB d)) (specRes_eulerP (tlB d)) (aK hd)
    (half_pos hα0)
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j ∈ Finset.range J, (|w j| + 2) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = min (α / (2 * (W + 1))) (1 / (W + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hb : ∀ j, ∃ b : Kf d, (b : Hs d) ∈ Loc d ∧ ‖p j - b‖ < η := fun j => by
    obtain ⟨b, hb, hb'⟩ := Metric.mem_closure_iff.1 (dense_D0 (d := d) (p j)) η hη0
    exact ⟨b, hb, by rwa [dist_eq_norm] at hb'⟩
  choose b hbL hbη using hb
  refine ⟨J, w, b, hw, hbL, fun m hm => ?_⟩
  -- comparison of the two sums
  have hcomp : ∀ (c : ℕ → ℂ) (r : ℝ), 0 ≤ r → (∀ j, ‖c j‖ ≤ r * (|w j| + 2)) →
      ‖∑ j ∈ Finset.range J, c j • p j - ∑ j ∈ Finset.range J, c j • b j‖ ≤ r * W * η := by
    intro c r hr hc
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.range J, (c j • p j - c j • b j)‖
        ≤ ∑ j ∈ Finset.range J, r * (|w j| + 2) * η := norm_sum_le_of_le _ fun j _ => by
          refine (norm_smul_sub_smul _ _ _).trans_le ?_
          exact mul_le_mul (hc j) (hbη j).le (norm_nonneg _) (by positivity)
      _ = r * W * η := by rw [hW, ← Finset.sum_mul, ← Finset.mul_sum]
  have hWη1 : W * η ≤ α / 2 := by
    have h1 : η ≤ α / (2 * (W + 1)) := by rw [hη]; exact min_le_left _ _
    refine (mul_le_mul_of_nonneg_left h1 hW0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hWη2 : W * η ≤ 1 := by
    have h1 : η ≤ 1 / (W + 1) := by rw [hη]; exact min_le_right _ _
    refine (mul_le_mul_of_nonneg_left h1 hW0).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hbsum : ∀ c : ℕ → ℂ, (∀ j, ‖c j‖ ≤ 2) → ‖∑ j ∈ Finset.range J, c j • b j‖ ≤ 2 * ‖aK (d := d) hd‖ + 1 := by
    intro c hc
    have h1 := hcomp c 1 zero_le_one fun j => by linarith [hc j, abs_nonneg (w j)]
    have h2 := hp1 c hc
    have h3 := norm_sub_le (∑ j ∈ Finset.range J, c j • p j)
      (∑ j ∈ Finset.range J, c j • p j - ∑ j ∈ Finset.range J, c j • b j)
    rw [sub_sub_cancel] at h3
    linarith
  -- the limiting function
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun ξ => ‖expOp (VE (tlB d)) ξ (aK hd) - aK hd -
      ∑ j ∈ Finset.range J, (phase ξ (w j) - 1) • b j‖ ^ 2 := ⟨_, rfl⟩
  have hV := uGroup_VE (tlB d)
  have hG1 : ∀ ξ, G ξ ≤ C ^ 2 := fun ξ => by
    rw [hG]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := hbsum (fun j => phase ξ (w j) - 1) fun j => norm_phase_sub_one_le_two _ _
    have h2 : ‖expOp (VE (tlB d)) ξ (aK hd) - aK hd‖ ≤ 2 * ‖aK hd‖ :=
      (norm_sub_le _ _).trans (by rw [ugroup_norm hV]; linarith)
    refine (norm_sub_le _ _).trans ?_
    rw [hC]; linarith
  have hG2 : ∀ ξ, G ξ ≤ α ^ 2 * ξ ^ 2 := fun ξ => by
    rw [hG, ← sq_abs ξ, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := hcomp (fun j => phase ξ (w j) - 1) |ξ| (abs_nonneg _) fun j =>
      (norm_phase_sub_one_le ξ (w j)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    have h2 := hp2 ξ
    have h3 := norm_add_le (expOp (VE (tlB d)) ξ (aK hd) - aK hd -
      ∑ j ∈ Finset.range J, (phase ξ (w j) - 1) • p j)
      (∑ j ∈ Finset.range J, (phase ξ (w j) - 1) • p j - ∑ j ∈ Finset.range J, (phase ξ (w j) - 1) • b j)
    rw [sub_add_sub_cancel] at h3
    have h4 := mul_le_mul_of_nonneg_left hWη1 (abs_nonneg ξ)
    linarith
  -- the functions on the windows
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ → ℝ, N = fun t ξ => if 1 ≤ t then
      ‖stripeFib hd J (fun j => m j t) b t (ξ / t)‖ ^ 2 else 0 := ⟨_, rfl⟩
  have hNt : ∀ t, 1 ≤ t → ∀ ξ, N t ξ = ‖stripeFib hd J (fun j => m j t) b t (ξ / t)‖ ^ 2 :=
    fun t ht ξ => by rw [hN]; exact ite_eq_left ht
  have hNmeas : ∀ t, Measurable (N t) := by
    intro t
    by_cases ht : 1 ≤ t
    · have e : N t = fun ξ => ‖stripeFib hd J (fun j => m j t) b t (ξ / t)‖ ^ 2 := funext (hNt t ht)
      rw [e]
      refine ((Continuous.norm ?_).pow 2).measurable
      unfold stripeFib
      refine (((continuous_Uf_k (tlB d) t (aK hd)).comp (continuous_id.div_const t)).sub
        continuous_const).sub (continuous_finsetSum _ fun j _ => ?_)
      have : Continuous fun ξ : ℝ => Fibre.ph (ξ / t) (m j t) := by unfold Fibre.ph; fun_prop
      exact (this.sub continuous_const).smul continuous_const
    · have e : N t = fun _ => 0 := funext fun ξ => by rw [hN]; exact ite_eq_right ht
      rw [e]; exact measurable_const
  have hNlim : ∀ ξ, ξ ≠ 0 → Tendsto (fun t => N t ξ) atTop (𝓝 (G ξ)) := by
    intro ξ _
    have h1 : Tendsto (fun t => stripeFib hd J (fun j => m j t) b t (ξ / t)) atTop
        (𝓝 (expOp (VE (tlB d)) ξ (aK hd) - aK hd - ∑ j ∈ Finset.range J, (phase ξ (w j) - 1) • b j)) := by
      unfold stripeFib
      refine ((euler_limit (tlB d) ξ (aK_mem_kerK0 hd)).sub_const _).sub (tendsto_finsetSum _ fun j _ => ?_)
      exact ((tendsto_ph_scale ξ (w j) (hm j)).sub_const 1).smul_const _
    have h2 := (h1.norm).pow 2
    rw [hG]
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact (hNt t ht ξ).symm
  have hNb : ∀ t, 0 < t → ∀ ξ, |ξ| ≤ Real.pi * t → 0 ≤ N t ξ ∧ N t ξ ≤ C ^ 2 ∧
      N t ξ ≤ (‖jK (d := d) hd‖ + W * (‖aK (d := d) hd‖ + ∑ j ∈ Finset.range J, ‖b j‖)) ^ 2 *
        (t * Dk (ξ / t)) ^ 2 := by
    intro t ht0 ξ _
    by_cases ht : 1 ≤ t
    · rw [hNt t ht]
      have hD0 : 0 ≤ Dk (ξ / t) := Dk_nonneg _
      refine ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) ?_ 2, ?_⟩
      · have h1 := hbsum (fun j => Fibre.ph (ξ / t) (m j t) - 1) fun j => norm_ph_sub_one_le_two _ _
        have h2 := norm_Uf_aK_sub_le_two hd t (ξ / t)
        refine (norm_sub_le _ _).trans ?_
        rw [hC]; linarith
      · rw [← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        have h2 := norm_Uf_aK_sub_le hd t (ξ / t)
        rw [abs_of_pos ht0] at h2
        have h3 : ‖∑ j ∈ Finset.range J, (Fibre.ph (ξ / t) (m j t) - 1) • b j‖ ≤
            ∑ j ∈ Finset.range J, (|w j| + 2) * (t * Dk (ξ / t)) * ∑ i ∈ Finset.range J, ‖b i‖ := by
          refine norm_sum_le_of_le _ fun j hj => ?_
          rw [norm_smul]
          refine mul_le_mul ?_ (Finset.single_le_sum (f := fun i => ‖b i‖) (fun i _ => norm_nonneg _) hj)
            (norm_nonneg _) (by positivity)
          refine (norm_ph_sub_one_le _ _).trans ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hD0
          have h4 := abs_sub_abs_le_abs_sub (m j t : ℝ) (w j * t)
          have h5 := hm j t
          rw [abs_mul, abs_of_pos ht0] at h4
          nlinarith [abs_nonneg (w j)]
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← hW] at h3
        refine (norm_sub_le _ _).trans ?_
        have h6 : 0 ≤ W * ‖aK (d := d) hd‖ * (t * Dk (ξ / t)) := by positivity
        calc _ ≤ t * (Dk (ξ / t) * ‖jK hd‖) + W * (t * Dk (ξ / t)) * ∑ i ∈ Finset.range J, ‖b i‖ :=
              add_le_add h2 h3
          _ ≤ _ := by linarith
    · have e : N t ξ = 0 := by rw [hN]; exact ite_eq_right ht
      rw [e]
      exact ⟨le_rfl, by positivity, by positivity⟩
  obtain ⟨hGi, hlim⟩ := tendsto_window_Dk (by positivity) (by positivity) hNmeas hNlim hNb
  have hI := integral_low_high hα0 hC0 hGi hG1 hG2
  have hI2 : (2 * Real.pi)⁻¹ * ∫ ξ, G ξ / ξ ^ 2 < ε ^ 2 := by
    calc (2 * Real.pi)⁻¹ * ∫ ξ, G ξ / ξ ^ 2 ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * C * α) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = ε ^ 2 / 2 := by rw [hα]; field_simp
      _ < ε ^ 2 := by linarith [sq_pos_of_pos hε]
  have hev := (hlim.const_mul (2 * Real.pi)⁻¹).eventually (gt_mem_nhds hI2)
  filter_upwards [hev, eventually_ge_atTop 1] with t ht ht1
  have ht0 : 0 < t := by linarith
  have e : ‖hidN (d := d) t + ∑ j ∈ Finset.range J, stripe (m j t) (b j : Hs d)‖ ^ 2 = t *
      ((2 * Real.pi)⁻¹ * ∫ ξ in Set.Ioc (-(Real.pi * t)) (Real.pi * t), N t ξ / (t * Dk (ξ / t)) ^ 2) := by
    rw [norm_sq_hidN_add_stripes hd J (fun j => m j t) b t, integral_brillouin_scale _ ht0, mul_left_comm,
      ← integral_const_mul t]
    refine congrArg (fun x => (2 * Real.pi)⁻¹ * x) ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ => ?_
    simp only [hNt t ht1]
    rcases eq_or_ne (Dk (ξ / t)) 0 with h | h
    · simp [h]
    · field_simp
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [e, mul_pow, Real.sq_sqrt ht0.le, mul_comm (ε ^ 2)]
  exact mul_le_mul_of_nonneg_left ht.le ht0.le

end Difference

end Kpz.Singlet
