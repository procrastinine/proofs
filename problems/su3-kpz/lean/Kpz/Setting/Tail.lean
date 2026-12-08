import Kpz.Setting.Dynamics
import Kpz.Setting.SwapTail

/-!
# Quasi-locality of the dynamics of a general nearest-neighbour chain

The `ℋ`-norm substitute for the Lieb–Robinson bound (eq:LR-local) of
`Kpz/Setting/SwapTail.lean`, for an arbitrary Hermitian bond `B : Bond d` with `M = B.M`. For
`O ∈ ℋ_{[a,a+r)}` and a site `y` at distance `≥ n` from `[a, a+r)`,

  `‖U_t O - E_y U_t O‖ ≤ ‖O‖ (8M|t|)^n / n! · e^{8M|t|}`     (`tail_U`),

where `E_y = E_{ℤ∖{y}}`. The proof is that of `Kpz/Setting/SwapTail.lean`, run in the rescaled time
`s = M|t|`: every bond commutator has norm `≤ 2M`, so the derivative of `ψ(s) = U^Λ_{±s/M} O`
obeys the same differential inequality as for the permutation chain, and the Grönwall step
`Kpz.Setting.gronwall_step` applies verbatim.

Consequences: `tail_U_exp` (`‖O‖ e^{32M|t| - n}`), `corr_decay` and `exists_decay`:
`|⟨A, U_t 𝖲^m O⟩| ≤ C e^{32M|t| - |m|}` for local `A ∈ ℋ_0` and local `O`.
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

namespace Bond

variable (B : Bond d)

/-- `E_y` commutes with the bond commutators of the bonds that do not contain `y`. -/
lemma EL_Kb_comm (b : ℤ) (L : ℕ) (X y : ℤ) (h1 : y ≠ X) (h2 : y ≠ X + 1) (v : Hs d) :
    EL (Ns y) (B.Kb b L X v) = B.Kb b L X (EL (Ns y) v) := by
  by_cases hy : b ≤ y ∧ y < b + L
  · obtain ⟨j, rfl⟩ : ∃ j : Fin L, y = b + (j : ℤ) :=
      ⟨⟨(y - b).toNat, by omega⟩, by simp; omega⟩
    unfold Kb
    rw [toMat_EL_site, ← emb_ptr, (siteMU j).ptr_sub,
      (siteMU j).ptr_mul_left (B.comm_bondF b X j h1 h2),
      (siteMU j).ptr_mul_right (B.comm_bondF b X j h1 h2)]
  · have hsub : Iv b L ⊆ Ns y := fun x hx hxy => hy (hxy ▸ hx)
    have hm : B.Kb b L X v ∈ HL (Ns y) := HL_mono hsub (emb_mem b _)
    rw [EL_of_mem hm]
    unfold Kb
    rw [toMat_EL_of_subset hsub]

lemma bond_comm_bound (b : ℤ) (L : ℕ) (X y : ℤ) (hy : y = X ∨ y = X + 1) (v : Hs d) :
    ‖EL (Ns y) (B.Kb b L X v) - B.Kb b L X (EL (Ns y) v)‖
      ≤ 4 * B.M * (‖v - EL (Ns X) v‖ + ‖v - EL (Ns (X + 1)) v‖) := by
  set w := EL (Ns X ∩ Ns (X + 1)) v with hw
  have hwm : w ∈ HL (Ns X ∩ Ns (X + 1)) := EL_mem _ _
  have k1 : B.Kb b L X w = 0 := B.Kb_eq_zero hwm b L (fun h => h.1 rfl) (fun h => h.2 rfl)
  have hsub : Ns X ∩ Ns (X + 1) ⊆ Ns y := by
    rintro x ⟨hx1, hx2⟩ hxy
    rcases hy with h | h
    · exact hx1 (hxy.trans h)
    · exact hx2 (hxy.trans h)
  have k2 : EL (Ns y) w = w := EL_of_mem (HL_mono hsub hwm)
  have e1 : B.Kb b L X v = B.Kb b L X (v - w) := by
    have := B.Kb_add b L X (v - w) w
    rw [sub_add_cancel, k1, add_zero] at this; exact this
  have e2 : B.Kb b L X (EL (Ns y) v) = B.Kb b L X (EL (Ns y) (v - w)) := by
    have e : EL (Ns y) v = EL (Ns y) (v - w) + w := by rw [map_sub, k2, sub_add_cancel]
    rw [e, B.Kb_add, k1, add_zero]
  rw [e1, e2]
  have n1 := B.norm_Kb_le b L X (v - w)
  have n2 := B.norm_Kb_le b L X (EL (Ns y) (v - w))
  have n3 := norm_EL_le (Ns y) (v - w)
  have n4 := norm_EL_le (Ns y) (B.Kb b L X (v - w))
  have n5 : ‖v - w‖ ≤ ‖v - EL (Ns X) v‖ + ‖v - EL (Ns (X + 1)) v‖ := norm_sub_EL_inter _ _ v
  have hM := B.M_pos
  have n6 : 2 * B.M * ‖EL (Ns y) (v - w)‖ ≤ 2 * B.M * ‖v - w‖ :=
    mul_le_mul_of_nonneg_left n3 (by positivity)
  have n7 : 2 * B.M * ‖v - w‖ ≤ 2 * B.M * (‖v - EL (Ns X) v‖ + ‖v - EL (Ns (X + 1)) v‖) :=
    mul_le_mul_of_nonneg_left n5 (by positivity)
  calc ‖EL (Ns y) (B.Kb b L X (v - w)) - B.Kb b L X (EL (Ns y) (v - w))‖
      ≤ ‖EL (Ns y) (B.Kb b L X (v - w))‖ + ‖B.Kb b L X (EL (Ns y) (v - w))‖ := norm_sub_le _ _
    _ ≤ 4 * B.M * (‖v - EL (Ns X) v‖ + ‖v - EL (Ns (X + 1)) v‖) := by linarith

/-- The commutator of `E_y` with the finite-volume Liouvillian is controlled by the tails at
`y - 1`, `y`, `y + 1`. -/
lemma KΛ_comm_bound (b : ℤ) (L : ℕ) (y : ℤ) (v : Hs d) :
    ‖EL (Ns y) (B.KΛ b L v) - B.KΛ b L (EL (Ns y) v)‖
      ≤ 4 * B.M * (2 * ‖v - EL (Ns y) v‖ + ‖v - EL (Ns (y - 1)) v‖
        + ‖v - EL (Ns (y + 1)) v‖) := by
  rw [KΛ_apply, KΛ_apply, map_sum, ← Finset.sum_sub_distrib]
  have hb : ∀ X, ‖EL (Ns y) (B.Kb b L X v) - B.Kb b L X (EL (Ns y) v)‖
      ≤ (if X = y then 4 * B.M * (‖v - EL (Ns y) v‖ + ‖v - EL (Ns (y + 1)) v‖) else 0)
        + (if X = y - 1 then 4 * B.M * (‖v - EL (Ns (y - 1)) v‖ + ‖v - EL (Ns y) v‖)
          else 0) := by
    intro X
    by_cases h1 : X = y
    · rw [h1, if_pos rfl, if_neg (by omega), add_zero]
      exact B.bond_comm_bound b L y y (Or.inl rfl) v
    · by_cases h2 : X = y - 1
      · rw [h2, if_neg (by omega), if_pos rfl, zero_add]
        have := B.bond_comm_bound b L (y - 1) y (Or.inr (by ring)) v
        rwa [sub_add_cancel] at this
      · rw [if_neg h1, if_neg h2, add_zero,
          B.EL_Kb_comm b L X y (fun h => h1 h.symm) (fun h => h2 (by omega)), sub_self,
          norm_zero]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ => hb X).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have p1 := norm_nonneg (v - EL (Ns y) v)
  have p2 := norm_nonneg (v - EL (Ns (y - 1)) v)
  have p3 := norm_nonneg (v - EL (Ns (y + 1)) v)
  have hM := B.M_pos
  split_ifs <;> nlinarith

lemma tail_deriv {b : ℤ} {L : ℕ} {ψ : ℝ → Hs d} {c : ℂ} (hc : c.re = 0) (hcn : ‖c‖ * B.M = 1)
    (hψ : ∀ s, HasDerivAt ψ (c • B.KΛ b L (ψ s)) s) (y : ℤ) (s : ℝ) :
    ∃ g' : ℝ, HasDerivAt (fun s => ‖ψ s - EL (Ns y) (ψ s)‖ ^ 2) g' s ∧
      g' ≤ 2 * ‖ψ s - EL (Ns y) (ψ s)‖ * (4 * (2 * ‖ψ s - EL (Ns y) (ψ s)‖
        + ‖ψ s - EL (Ns (y - 1)) (ψ s)‖ + ‖ψ s - EL (Ns (y + 1)) (ψ s)‖)) := by
  set Q : Hs d →L[ℂ] Hs d := ContinuousLinearMap.id ℂ (Hs d) - EL (Ns y) with hQ
  have hQa : ∀ v, Q v = v - EL (Ns y) v := fun v => rfl
  have h1 : HasDerivAt (fun s => Q (ψ s)) (Q (c • B.KΛ b L (ψ s))) s :=
    ((Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hψ s))
  have h2 := hasDerivAt_norm_sq_complex h1
  refine ⟨_, h2, ?_⟩
  set x := Q (ψ s) with hx
  set D := EL (Ns y) (B.KΛ b L (ψ s)) - B.KΛ b L (EL (Ns y) (ψ s)) with hD
  have e : Q (c • B.KΛ b L (ψ s)) = c • B.KΛ b L x - c • D := by
    simp only [hx, hD, hQa, map_smul, map_sub, smul_sub]; abel
  have hr : (⟪x, B.KΛ b L x⟫_ℂ).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [inner_conj_symm, B.KΛ_symm]
  have hin : (⟪x, Q (c • B.KΛ b L (ψ s))⟫_ℂ).re = -(c * ⟪x, D⟫_ℂ).re := by
    rw [e, inner_sub_right, inner_smul_right, inner_smul_right, Complex.sub_re,
      Complex.mul_re, hc, hr]; ring
  have hDn := B.KΛ_comm_bound b L y (ψ s)
  have hxn : ‖x‖ = ‖ψ s - EL (Ns y) (ψ s)‖ := rfl
  have h3 : -(c * ⟪x, D⟫_ℂ).re ≤ ‖x‖ * (‖c‖ * ‖D‖) := by
    have a1 : -(c * ⟪x, D⟫_ℂ).re ≤ ‖c * ⟪x, D⟫_ℂ‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [norm_mul] at a1
    have a2 := norm_inner_le_norm (𝕜 := ℂ) x D
    have := mul_le_mul_of_nonneg_left a2 (norm_nonneg c)
    nlinarith
  have hcD : ‖c‖ * ‖D‖ ≤ 4 * (2 * ‖ψ s - EL (Ns y) (ψ s)‖
      + ‖ψ s - EL (Ns (y - 1)) (ψ s)‖ + ‖ψ s - EL (Ns (y + 1)) (ψ s)‖) := by
    have := mul_le_mul_of_nonneg_left hDn (norm_nonneg c)
    calc ‖c‖ * ‖D‖ ≤ ‖c‖ * (4 * B.M * (2 * ‖ψ s - EL (Ns y) (ψ s)‖
          + ‖ψ s - EL (Ns (y - 1)) (ψ s)‖ + ‖ψ s - EL (Ns (y + 1)) (ψ s)‖)) := this
      _ = (‖c‖ * B.M) * (4 * (2 * ‖ψ s - EL (Ns y) (ψ s)‖
          + ‖ψ s - EL (Ns (y - 1)) (ψ s)‖ + ‖ψ s - EL (Ns (y + 1)) (ψ s)‖)) := by ring
      _ = _ := by rw [hcn, one_mul]
  rw [hin, ← hxn]
  have hx0 := norm_nonneg x
  calc 2 * -(c * ⟪x, D⟫_ℂ).re ≤ 2 * (‖x‖ * (‖c‖ * ‖D‖)) := by linarith
    _ ≤ 2 * (‖x‖ * (4 * (2 * ‖ψ s - EL (Ns y) (ψ s)‖
        + ‖ψ s - EL (Ns (y - 1)) (ψ s)‖ + ‖ψ s - EL (Ns (y + 1)) (ψ s)‖))) := by
        have := mul_le_mul_of_nonneg_left hcD hx0; linarith
    _ = _ := by rw [hxn]; ring

/-! ### Finite volume -/

lemma UΛ_KΛ (b : ℤ) (L : ℕ) (t : ℝ) (v : Hs d) :
    B.KΛ b L (B.UΛ b L t v) = B.UΛ b L t (B.KΛ b L v) :=
  (B.analytic_KΛloc b L).intertwine (B.analytic_KΛloc b L) (B.KΛ b L)
    (fun F O => by rw [KΛloc_coe, KΛloc_coe]; exact B.KΛ_symm b L _ _) t v

lemma norm_UΛ (b : ℤ) (L : ℕ) (t : ℝ) (v : Hs d) : ‖B.UΛ b L t v‖ = ‖v‖ :=
  (B.analytic_KΛloc b L).norm_U t v

lemma UΛ_zero (b : ℤ) (L : ℕ) (v : Hs d) : B.UΛ b L 0 v = v := by
  unfold UΛ; rw [(B.analytic_KΛloc b L).U_zero]; rfl

lemma hasDerivAt_UΛ (b : ℤ) (L : ℕ) {O : Hs d} (hO : O ∈ Loc d) (σ : ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => B.UΛ b L (σ * s) O)
      (((σ : ℂ) * Complex.I) • B.KΛ b L (B.UΛ b L (σ * s) O)) s := by
  have h1 := (B.analytic_KΛloc b L).hasDerivAt_U ⟨O, hO⟩ (σ * s)
  have h2 : HasDerivAt (fun s : ℝ => σ * s) σ s := by
    simpa using (hasDerivAt_id s).const_mul σ
  have h3 := h1.scomp s h2
  have e : ((σ : ℂ) * Complex.I) • B.KΛ b L (B.UΛ b L (σ * s) O)
      = σ • ((B.analytic_KΛloc b L).U (σ * s))
          (Complex.I • ((B.KΛloc b L ⟨O, hO⟩ : Loc d) : Hs d)) := by
    rw [← smul_smul, Complex.coe_smul, UΛ_KΛ, map_smul, KΛloc_coe]; rfl
  rw [e]
  exact h3

theorem tailΛ_aux (b : ℤ) (L : ℕ) {a : ℤ} {r : ℕ} {O : Hs d} (hO : O ∈ HL (Iv a r)) (σ : ℝ)
    (hσ : |σ| * B.M = 1) :
    ∀ (n : ℕ) (y : ℤ), (n = 0 ∨ y ≤ a - n ∨ a + r - 1 + n ≤ y) → ∀ s : ℝ, 0 ≤ s →
      ‖B.UΛ b L (σ * s) O - EL (Ns y) (B.UΛ b L (σ * s) O)‖
        ≤ ‖O‖ * (8 * s) ^ n / n.factorial * Real.exp (8 * s) := by
  intro n
  induction n with
  | zero =>
    intro y _ s hs
    have h1 := norm_sub_EL_le_norm (Ns y) (B.UΛ b L (σ * s) O)
    rw [norm_UΛ] at h1
    have h2 : 1 ≤ Real.exp (8 * s) := Real.one_le_exp (by positivity)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    nlinarith [norm_nonneg O]
  | succ n ih =>
    intro y hy s hs
    set ψ : ℝ → Hs d := fun s => B.UΛ b L (σ * s) O with hψdef
    have hψ : ∀ s, HasDerivAt ψ (((σ : ℂ) * Complex.I) • B.KΛ b L (ψ s)) s :=
      fun s => B.hasDerivAt_UΛ b L (mem_Loc_of_mem hO) σ s
    have hc : ((σ : ℂ) * Complex.I).re = 0 := by simp
    have hcn : ‖(σ : ℂ) * Complex.I‖ * B.M = 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, hσ]
    set g : ℝ → ℝ := fun s => ‖ψ s - EL (Ns y) (ψ s)‖ ^ 2 with hg
    have hgd := fun s => B.tail_deriv hc hcn hψ y s
    have hdiff : Differentiable ℝ g := fun s => (hgd s).choose_spec.1.differentiableAt
    have hsq : ∀ s, √(g s) = ‖ψ s - EL (Ns y) (ψ s)‖ := fun s => Real.sqrt_sq (norm_nonneg _)
    have hg0 : g 0 = 0 := by
      have hsub : Iv a r ⊆ Ns y := fun x hx hxy => by
        simp only [Iv, Set.mem_setOf_eq] at hx; omega
      show ‖B.UΛ b L (σ * 0) O - EL (Ns y) (B.UΛ b L (σ * 0) O)‖ ^ 2 = 0
      rw [mul_zero, UΛ_zero, EL_of_mem (HL_mono hsub hO), sub_self, norm_zero]; norm_num
    have hb : ∀ u, 0 ≤ u → deriv g u ≤ 2 * √(g u) *
        (8 * √(g u) + 8 * (‖O‖ * (8 * u) ^ n / n.factorial * Real.exp (8 * u))) := by
      intro u hu
      obtain ⟨g', hg', hle⟩ := hgd u
      rw [hg'.deriv, hsq]
      have i1 := ih (y - 1) (by omega) u hu
      have i2 := ih (y + 1) (by omega) u hu
      refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      show _ ≤ 8 * ‖ψ u - EL (Ns y) (ψ u)‖
        + 8 * (‖O‖ * (8 * u) ^ n / n.factorial * Real.exp (8 * u))
      linarith
    have key := gronwall_step (g := g) (M := ‖O‖) (n := n) (norm_nonneg O) hg0
      (fun s => sq_nonneg _) hdiff hb s hs
    rw [hsq] at key; exact key

/-- Finite-volume tail bound, uniform in the volume. -/
theorem tailΛ (b : ℤ) (L : ℕ) {a : ℤ} {r : ℕ} {O : Hs d} (hO : O ∈ HL (Iv a r)) (n : ℕ) (y : ℤ)
    (hy : n = 0 ∨ y ≤ a - n ∨ a + r - 1 + n ≤ y) (t : ℝ) :
    ‖B.UΛ b L t O - EL (Ns y) (B.UΛ b L t O)‖
      ≤ ‖O‖ * (8 * B.M * |t|) ^ n / n.factorial * Real.exp (8 * B.M * |t|) := by
  have hM := B.M_pos
  have hs : 0 ≤ B.M * |t| := by positivity
  rcases le_total 0 t with h | h
  · have hσ : |B.M⁻¹| * B.M = 1 := by
      rw [abs_of_pos (inv_pos.2 hM), inv_mul_cancel₀ hM.ne']
    have := B.tailΛ_aux b L hO B.M⁻¹ hσ n y hy (B.M * |t|) hs
    rw [show B.M⁻¹ * (B.M * |t|) = t by rw [abs_of_nonneg h]; field_simp] at this
    simpa [mul_assoc] using this
  · have hσ : |(-B.M⁻¹)| * B.M = 1 := by
      rw [abs_neg, abs_of_pos (inv_pos.2 hM), inv_mul_cancel₀ hM.ne']
    have := B.tailΛ_aux b L hO (-B.M⁻¹) hσ n y hy (B.M * |t|) hs
    rw [show -B.M⁻¹ * (B.M * |t|) = t by rw [abs_of_nonpos h]; field_simp] at this
    simpa [mul_assoc] using this

/-! ### Infinite volume -/

/-- **Quasi-locality of `U_t` in `ℋ`** (substitute for eq:LR-local): the part of
`U_t O` that acts nontrivially on a site at distance `≥ n` from the support of `O` has norm
`≤ ‖O‖ (8M|t|)^n/n! e^{8M|t|}`. -/
theorem tail_U {a : ℤ} {r : ℕ} {O : Hs d} (hO : O ∈ HL (Iv a r)) (n : ℕ) (y : ℤ)
    (hy : n = 0 ∨ y ≤ a - n ∨ a + r - 1 + n ≤ y) (t : ℝ) :
    ‖B.U t O - EL (Ns y) (B.U t O)‖
      ≤ ‖O‖ * (8 * B.M * |t|) ^ n / n.factorial * Real.exp (8 * B.M * |t|) := by
  have h1 := B.tendsto_UΛ t O
  have h2 : Tendsto (fun N : ℕ => ‖B.UΛ (-(N : ℤ)) (2 * N + 1) t O
      - EL (Ns y) (B.UΛ (-(N : ℤ)) (2 * N + 1) t O)‖) atTop
        (𝓝 ‖B.U t O - EL (Ns y) (B.U t O)‖) :=
    (h1.sub (((EL (d := d) (Ns y)).continuous.tendsto _).comp h1)).norm
  exact le_of_tendsto h2 (Eventually.of_forall fun N => B.tailΛ _ _ hO n y hy t)

/-- Exponential form of `tail_U`. -/
theorem tail_U_exp {a : ℤ} {r : ℕ} {O : Hs d} (hO : O ∈ HL (Iv a r)) (n : ℕ) (y : ℤ)
    (hy : n = 0 ∨ y ≤ a - n ∨ a + r - 1 + n ≤ y) (t : ℝ) :
    ‖B.U t O - EL (Ns y) (B.U t O)‖ ≤ ‖O‖ * Real.exp (32 * B.M * |t| - n) := by
  have hM := B.M_pos
  have h1 := B.tail_U hO n y hy t
  have h2 := decay_le (x := 8 * B.M * |t|) (by positivity) n
  have e : ‖O‖ * (8 * B.M * |t|) ^ n / n.factorial * Real.exp (8 * B.M * |t|)
      = ‖O‖ * ((8 * B.M * |t|) ^ n / n.factorial * Real.exp (8 * B.M * |t|)) := by ring
  rw [e] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg O)
  have e2 : 4 * (8 * B.M * |t|) - (n : ℝ) = 32 * B.M * |t| - n := by ring
  rw [e2] at h3
  exact h1.trans h3

/-! ### Correlations -/

/-- **Decay of correlations** (the consequence of eq:LR-local used in lem:symmetries and
lem:measures-everywhere). -/
theorem corr_decay {x a : ℤ} {r' r : ℕ} {A O : Hs d} (hA : A ∈ HL (Iv x r')) (hA0 : A ∈ H0)
    (hO : O ∈ HL (Iv a r)) (t : ℝ) (m : ℤ) :
    ‖⟪A, B.U t (Sh m O)⟫_ℂ‖
      ≤ r' * ‖A‖ * ‖O‖
        * Real.exp (32 * B.M * |t| + ((|x| + |a| + r + r' : ℤ) : ℝ) - |(m : ℝ)|) := by
  set n : ℕ := (|m| - (|x| + |a| + r + r')).toNat with hn
  have hO' := Sh_mem_HL hO m
  have hnn : ((|m| - (|x| + |a| + r + r') : ℤ) : ℝ) ≤ (n : ℝ) := by
    have : (|m| - (|x| + |a| + r + r') : ℤ) ≤ (n : ℤ) := Int.self_le_toNat _
    exact_mod_cast this
  have hexp : Real.exp (32 * B.M * |t| - n)
      ≤ Real.exp (32 * B.M * |t| + ((|x| + |a| + r + r' : ℤ) : ℝ) - |(m : ℝ)|) := by
    apply Real.exp_le_exp.2
    have e : |(m : ℝ)| = ((|m| : ℤ) : ℝ) := by rw [Int.cast_abs]
    rw [e]
    push_cast at hnn ⊢
    linarith
  have hb : ∀ j ∈ Finset.range r', ‖B.U t (Sh m O) - EL (Ns (x + j)) (B.U t (Sh m O))‖
      ≤ ‖O‖ * Real.exp (32 * B.M * |t| - n) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hfar : n = 0 ∨ x + (j : ℤ) ≤ a + m - n ∨ a + m + r - 1 + n ≤ x + j := by
      have hn' : (n : ℤ) = max (|m| - (|x| + |a| + r + r')) 0 := by
        rw [hn, Int.toNat_eq_max]
      rcases abs_cases m with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases x with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rcases abs_cases a with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
        rcases max_cases (|m| - (|x| + |a| + r + r')) 0 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
    have := B.tail_U_exp hO' n (x + j) hfar t
    rwa [LinearIsometryEquiv.norm_map] at this
  have h1 := inner_tail_le hA hA0 (B.U t (Sh m O))
  have h2 : ∑ j ∈ Finset.range r', ‖B.U t (Sh m O) - EL (Ns (x + j)) (B.U t (Sh m O))‖
      ≤ r' * (‖O‖ * Real.exp (32 * B.M * |t| - n)) := by
    have := Finset.sum_le_sum hb
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have hA' := norm_nonneg A
  have hO'' := norm_nonneg O
  calc ‖⟪A, B.U t (Sh m O)⟫_ℂ‖ ≤ ‖A‖ * (r' * (‖O‖ * Real.exp (32 * B.M * |t| - n))) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hA')
    _ ≤ ‖A‖ * (r' * (‖O‖ * Real.exp (32 * B.M * |t| + ((|x| + |a| + r + r' : ℤ) : ℝ)
          - |(m : ℝ)|))) := by
        gcongr
    _ = _ := by ring

/-- Decay of correlations for local vectors, existence form. -/
theorem exists_decay {A O : Hs d} (hA : A ∈ Loc d) (hA0 : A ∈ H0) (hO : O ∈ Loc d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (m : ℤ),
      ‖⟪A, B.U t (Sh m O)⟫_ℂ‖ ≤ C * Real.exp (32 * B.M * |t| - |(m : ℝ)|) := by
  obtain ⟨N, hN⟩ := hA
  obtain ⟨N', hN'⟩ := hO
  refine ⟨(2 * N + 1 : ℕ) * ‖A‖ * ‖O‖ * Real.exp
    ((|(-(N : ℤ))| + |(-(N' : ℤ))| + (2 * N' + 1 : ℕ) + (2 * N + 1 : ℕ) : ℤ) : ℝ), by positivity,
    fun t m => ?_⟩
  have := B.corr_decay hN hA0 hN' t m
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2; ring

end Bond

end Kpz.Setting
