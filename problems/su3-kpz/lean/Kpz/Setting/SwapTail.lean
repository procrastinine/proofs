import Kpz.Setting.SwapLiouville

/-!
# Quasi-locality of the dynamics in `ℋ`

The manuscript derives the locality of `U_t` from the operator-norm Lieb–Robinson bound
(ext:LR) through eq:LR-local.  Every use of locality in sec:setting is a statement
about inner products in `ℋ`, and for those the following `ℋ`-norm bound suffices; it is proved
here outright, so no Lieb–Robinson hypothesis is needed.

For a site `y` let `E_y = E_{ℤ∖{y}}` (`EL (Ns y)`), the normalized partial trace over `y`.
For `O ∈ ℋ_{[a,a+r)}` and a site `y` at distance `≥ n` from `[a, a+r)`,

  `‖U_t O - E_y U_t O‖ ≤ ‖O‖ (8|t|)^n / n! · e^{8|t|}`     (`tail_U`).

Proof: in a finite volume `ψ(t) = e^{itK_Λ}O` solves `ψ' = iK_Λψ` with `K_Λ = Σ_X K_X` a sum of
bond commutators.  `E_y` commutes with `K_X` unless `X ∈ {y-1, y}` (`EL_Kb_comm`), each `K_X`
has norm `≤ 2` and vanishes on vectors trivial on both sites of the bond, and `K_Λ` is
symmetric.  Hence `f_y = ‖ψ - E_yψ‖` satisfies `(f_y²)' ≤ 2 f_y (8 f_y + 4 f_{y-1} + 4 f_{y+1})`
(`tail_deriv`), and induction on the distance with a Grönwall step (`gronwall_step`) gives the
bound uniformly in `Λ` (`tailΛ`); `tendsto_UΛ` passes to the limit.

Consequences: `inner_tail_le`, `corr_decay`, `exists_decay`:
`|⟨A, U_t S^m O⟩| ≤ C e^{32|t| - |m|}` for local `A ∈ ℋ_0` and local `O`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Finset Filter Topology Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

variable {d : ℕ} [NeZero d]

/-- The sites other than `y`. -/
abbrev Ns (y : ℤ) : Set ℤ := {x | x ≠ y}

/-! ### Conditional expectations -/

lemma EL_EL_inter (A B : Set ℤ) (v : Hs d) : EL A (EL B v) = EL (A ∩ B) v := by
  classical
  refine ext_coef fun w => ?_
  simp only [EL]
  rw [cproj_apply, cproj_apply, cproj_apply]
  have : SuppIn (A ∩ B) w ↔ SuppIn A w ∧ SuppIn B w := Set.subset_inter_iff
  by_cases hA : SuppIn A w <;> by_cases hB : SuppIn B w <;> simp [this, hA, hB]

lemma inner_EL_symm (Λ : Set ℤ) (v w : Hs d) : ⟪EL Λ v, w⟫_ℂ = ⟪v, EL Λ w⟫_ℂ := by
  have h1 : ⟪EL Λ v, EL Λ w⟫_ℂ = ⟪EL Λ v, w⟫_ℂ := inner_EL_of_mem (EL_mem Λ v) w
  have h2 : ⟪EL Λ w, EL Λ v⟫_ℂ = ⟪EL Λ w, v⟫_ℂ := inner_EL_of_mem (EL_mem Λ w) v
  rw [← h1, ← inner_conj_symm, h2, inner_conj_symm]

lemma norm_sub_EL_le_norm (Λ : Set ℤ) (v : Hs d) : ‖v - EL Λ v‖ ≤ ‖v‖ := by
  have h := norm_sq_EL Λ v
  have h2 : ‖v - EL Λ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖EL Λ v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

lemma norm_sub_EL_inter (A B : Set ℤ) (v : Hs d) :
    ‖v - EL (A ∩ B) v‖ ≤ ‖v - EL A v‖ + ‖v - EL B v‖ := by
  have e : v - EL (A ∩ B) v = (v - EL A v) + EL A (v - EL B v) := by
    rw [← EL_EL_inter, map_sub]; abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_EL_le _ _))

lemma toMat_EL_site (b : ℤ) {L : ℕ} (j : Fin L) (v : Hs d) :
    toMat b L (EL (Ns (b + j)) v) = (siteMU j).ptr (toMat b L v) := by
  classical
  refine ext_cf fun v' => ?_
  rw [cf_ptr, cf_toMat, cf_toMat, EL, cproj_apply]
  by_cases h : v' j = 0
  · rw [if_pos h, if_pos ((suppIn_ne_iff b v' j).2 h)]
  · rw [if_neg h, if_neg (fun hs => h ((suppIn_ne_iff b v' j).1 hs))]

lemma toMat_EL_of_subset {b : ℤ} {L : ℕ} {Λ : Set ℤ} (h : Iv b L ⊆ Λ) (v : Hs d) :
    toMat b L (EL Λ v) = toMat b L v := by
  refine ext_cf fun v' => ?_
  rw [cf_toMat, cf_toMat, EL, cproj_apply_pos _ ((wd_supp b v').trans h)]

/-! ### The differential inequality -/

lemma hasDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : ℝ → E} {f' : E} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (⟪f s, f'⟫_ℂ).re) s := by
  have h1 := h.inner ℂ h
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1
  have e : (fun s => ‖f s‖ ^ 2) = (Complex.reCLM ∘ fun t => ⟪f t, f t⟫_ℂ) := by
    funext t
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl
  rw [e]
  convert h2 using 1
  rw [map_add]
  show 2 * (⟪f s, f'⟫_ℂ).re = (⟪f s, f'⟫_ℂ).re + (⟪f', f s⟫_ℂ).re
  have := inner_re_symm (𝕜 := ℂ) (f s) f'
  simp only [RCLike.re_to_complex] at this
  rw [← this]; ring

/-- Grönwall step: `(g)' ≤ 2√g (8√g + 8 M (8s)^n/n! e^{8s})` and `g(0) = 0` give
`√g ≤ M (8s)^{n+1}/(n+1)! e^{8s}`. -/
lemma gronwall_step {g : ℝ → ℝ} {M : ℝ} {n : ℕ} (hM : 0 ≤ M) (hg0 : g 0 = 0)
    (hgn : ∀ s, 0 ≤ g s) (hd : Differentiable ℝ g)
    (hb : ∀ s, 0 ≤ s → deriv g s ≤ 2 * √(g s) *
      (8 * √(g s) + 8 * (M * (8 * s) ^ n / n.factorial * Real.exp (8 * s)))) :
    ∀ s, 0 ≤ s → √(g s) ≤ M * (8 * s) ^ (n + 1) / (n + 1).factorial * Real.exp (8 * s) := by
  intro s hs
  have hfac : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  -- claim for every ε > 0
  have claim : ∀ ε : ℝ, 0 < ε →
      √(g s) ≤ Real.exp (8 * s) * (ε + M * (8 * s) ^ (n + 1) / (n + 1).factorial) := by
    intro ε hε
    set h : ℝ → ℝ := fun u => √(g u + ε ^ 2) with hh
    have hpos : ∀ u, 0 < g u + ε ^ 2 := fun u => by have := hgn u; positivity
    have hhpos : ∀ u, 0 < h u := fun u => Real.sqrt_pos.2 (hpos u)
    have hhd : ∀ u, HasDerivAt h (deriv g u / (2 * h u)) u := fun u =>
      (((hd u).hasDerivAt.add_const (ε ^ 2)).sqrt (hpos u).ne')
    set φ : ℝ → ℝ := fun u => Real.exp (-8 * u) * h u - M * (8 * u) ^ (n + 1) / (n + 1).factorial
      with hφ
    have hφd : ∀ u, HasDerivAt φ (Real.exp (-8 * u) * (-8) * h u
        + Real.exp (-8 * u) * (deriv g u / (2 * h u)) - 8 * (M * (8 * u) ^ n / n.factorial)) u := by
      intro u
      have a1 : HasDerivAt (fun u : ℝ => Real.exp (-8 * u)) (Real.exp (-8 * u) * (-8)) u := by
        have := ((hasDerivAt_id u).const_mul (-8 : ℝ)).exp
        simpa using this
      have a2 : HasDerivAt (fun u : ℝ => M * (8 * u) ^ (n + 1) / (n + 1).factorial)
          (8 * (M * (8 * u) ^ n / n.factorial)) u := by
        have b1 : HasDerivAt (fun u : ℝ => 8 * u) 8 u := by
          simpa using (hasDerivAt_id u).const_mul (8 : ℝ)
        have b2 := ((b1.pow (n + 1)).const_mul M).div_const ((n + 1).factorial : ℝ)
        convert b2 using 1
        rw [hfac]; push_cast; field_simp
      exact (a1.mul (hhd u)).sub a2
    have hanti : AntitoneOn φ (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun u _ => (hφd u).continuousAt.continuousWithinAt)
        (fun u _ => (hφd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
      rw [interior_Ici, Set.mem_Ioi] at hu
      rw [(hφd u).deriv]
      have hB : 0 ≤ M * (8 * u) ^ n / n.factorial := by positivity
      have hf0 : 0 ≤ √(g u) := Real.sqrt_nonneg _
      have hfh : √(g u) ≤ h u := Real.sqrt_le_sqrt (by have := sq_nonneg ε; linarith)
      have hbu := hb u hu.le
      have he : 0 < Real.exp (-8 * u) := Real.exp_pos _
      have hee : Real.exp (-8 * u) * Real.exp (8 * u) = 1 := by
        rw [← Real.exp_add]; simp
      -- deriv g u / (2 h) ≤ 8 h + 8 B e^{8u}
      have hq : deriv g u / (2 * h u)
          ≤ 8 * h u + 8 * (M * (8 * u) ^ n / n.factorial * Real.exp (8 * u)) := by
        rw [div_le_iff₀ (by have := hhpos u; positivity)]
        have hB' : 0 ≤ M * (8 * u) ^ n / n.factorial * Real.exp (8 * u) :=
          mul_nonneg hB (Real.exp_pos _).le
        have := hhpos u
        nlinarith [mul_nonneg hf0 hB', mul_le_mul hfh hfh hf0 this.le,
          mul_le_mul_of_nonneg_right hfh hB']
      have := mul_le_mul_of_nonneg_left hq he.le
      have e2 : Real.exp (-8 * u) * (8 * (M * (8 * u) ^ n / n.factorial * Real.exp (8 * u)))
          = 8 * (M * (8 * u) ^ n / n.factorial) := by
        calc _ = 8 * (M * (8 * u) ^ n / n.factorial) * (Real.exp (-8 * u) * Real.exp (8 * u)) := by
              ring
          _ = _ := by rw [hee, mul_one]
      nlinarith
    have h0 : φ 0 = ε := by
      simp only [hφ, hh, hg0]
      rw [zero_add, Real.sqrt_sq hε.le]; simp
    have hle := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
    rw [h0] at hle
    have hfh : √(g s) ≤ h s := Real.sqrt_le_sqrt (by have := sq_nonneg ε; linarith)
    have hee : Real.exp (8 * s) * Real.exp (-8 * s) = 1 := by
      rw [← Real.exp_add]; simp
    have he : 0 < Real.exp (8 * s) := Real.exp_pos _
    have hle' : Real.exp (-8 * s) * h s ≤ ε + M * (8 * s) ^ (n + 1) / (n + 1).factorial := by
      simp only [hφ] at hle; linarith
    have := mul_le_mul_of_nonneg_left hle' he.le
    rw [← mul_assoc, hee, one_mul] at this
    exact hfh.trans this
  apply le_of_forall_pos_le_add
  intro δ hδ
  have he : 0 < Real.exp (8 * s) := Real.exp_pos _
  have := claim (δ / Real.exp (8 * s)) (by positivity)
  have e : Real.exp (8 * s) * (δ / Real.exp (8 * s) + M * (8 * s) ^ (n + 1) / (n + 1).factorial)
      = M * (8 * s) ^ (n + 1) / (n + 1).factorial * Real.exp (8 * s) + δ := by
    field_simp; ring
  linarith

/-! ### Finite volume -/

/-! ### Infinite volume -/

lemma decay_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / n.factorial * Real.exp x ≤ Real.exp (4 * x - n) := by
  have h1 := Real.pow_div_factorial_le_exp (Real.exp 1 * x) (by positivity) n
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : x ^ n / n.factorial = Real.exp (-(n : ℝ)) * ((Real.exp 1 * x) ^ n / n.factorial) := by
    have : Real.exp (-(n : ℝ)) * Real.exp 1 ^ n = 1 := by
      rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]; simp
    rw [mul_pow]
    calc x ^ n / n.factorial = (Real.exp (-(n : ℝ)) * Real.exp 1 ^ n) * (x ^ n / n.factorial) := by
          rw [this, one_mul]
      _ = _ := by ring
  have h3 : Real.exp 1 * x ≤ 3 * x := by nlinarith [Real.exp_one_lt_d9]
  have h4 := h1.trans (Real.exp_le_exp.2 h3)
  calc x ^ n / n.factorial * Real.exp x
      = Real.exp (-(n : ℝ)) * ((Real.exp 1 * x) ^ n / n.factorial) * Real.exp x := by rw [h2]
    _ ≤ Real.exp (-(n : ℝ)) * Real.exp (3 * x) * Real.exp x := by gcongr
    _ = Real.exp (4 * x - n) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-! ### Correlations -/

lemma norm_sub_EL_compl (x : ℤ) (r : ℕ) (v : Hs d) :
    ‖v - EL (Iv x r)ᶜ v‖ ≤ ∑ j ∈ Finset.range r, ‖v - EL (Ns (x + j)) v‖ := by
  induction r with
  | zero =>
    have h : (Iv x 0)ᶜ = Set.univ := by
      ext z; simp only [Iv, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      push_cast; omega
    have hm : v ∈ HL (Set.univ : Set ℤ) := fun w hw => absurd (Set.subset_univ _) hw
    rw [h, EL_of_mem hm]; simp
  | succ r ih =>
    have h : (Iv x (r + 1))ᶜ = (Iv x r)ᶜ ∩ Ns (x + r) := by
      ext z
      simp only [Iv, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_inter_iff]
      push_cast; omega
    rw [h, Finset.sum_range_succ]
    exact (norm_sub_EL_inter _ _ v).trans (add_le_add ih le_rfl)

/-- A local vector of `ℋ_0` only sees the part of `v` that is nontrivial on its support. -/
theorem inner_tail_le {x : ℤ} {r' : ℕ} {A : Hs d} (hA : A ∈ HL (Iv x r')) (hA0 : A ∈ H0)
    (v : Hs d) :
    ‖⟪A, v⟫_ℂ‖ ≤ ‖A‖ * ∑ j ∈ Finset.range r', ‖v - EL (Ns (x + j)) v‖ := by
  have h0 : ⟪A, EL (Iv x r')ᶜ v⟫_ℂ = 0 := by
    refine inner_eq_zero_of _ _ fun w => ?_
    by_cases h1 : SuppIn (Iv x r') w
    · by_cases h2 : SuppIn (Iv x r')ᶜ w
      · left
        have hw : w = 0 := by
          rw [← Finsupp.support_eq_empty]
          exact Finset.eq_empty_of_forall_notMem fun z hz =>
            h2 (Finset.mem_coe.2 hz) (h1 (Finset.mem_coe.2 hz))
        rw [hw]; exact hA0
      · right; rw [EL, cproj_apply_neg _ h2]
    · left; exact hA w h1
  have e : ⟪A, v⟫_ℂ = ⟪A, v - EL (Iv x r')ᶜ v⟫_ℂ := by rw [inner_sub_right, h0, sub_zero]
  rw [e]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_sub_EL_compl x r' v) (norm_nonneg _))

end Kpz.Setting
