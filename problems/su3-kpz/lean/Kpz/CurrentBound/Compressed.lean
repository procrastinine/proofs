import Kpz.CurrentBound.Proj

/-!
# Step 3 of prop:block: the compressed channel and its `Λ`-conjugate

`L_ν = Σ_{|T|,|S| ≤ J} (ν^{|S|}/ν^{|T|}) P_T 𝒯 P_S`; `L_1 = P𝒯P` (`L1_eq`) and
`L_μ ∘ Λ = Λ ∘ L_1` for `Λ = Σ_{|S| ≤ J} μ^{-|S|} P_S` (`Lw_Lam`), so `L_μ = ΛLΛ⁻¹` on `Ran P`.

* `step3` (Step 3 of the proof of prop:block): on the adjoint component,
  `‖L_ν z - c P z‖ ≤ (r c(2J) + ε₂ + 8μ) ‖z‖` for `μ ≤ ν ≤ 1`, given Step 2's input
  `‖P_S 𝒯_S z - c z‖ ≤ ε₂ ‖z‖` (hypothesis `hH2`, proved concretely from lem:coherent-channel and
  lem:adjoint-scalar).
* `Lw_iter_le`: `‖L_ν^m z‖ ≤ ρ^m ‖z‖` once `|c| + (that) ≤ ρ`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.CurrentBound

open Kpz.Lax

lemma hn_sum_le {m : Type*} [Fintype m] [DecidableEq m] {κ : Type*} (t : Finset κ)
    (f : κ → Matrix m m ℂ) : hn (∑ i ∈ t, f i) ≤ ∑ i ∈ t, hn (f i) := by
  unfold hn; rw [map_sum]; exact norm_sum_le _ _

/-- Patterns with at most `J` occupied sites. -/
def small (r J : ℕ) : Finset (Finset (Fin r)) := univ.filter (fun S => S.card ≤ J)

lemma mem_small {r J : ℕ} {S : Finset (Fin r)} : S ∈ small r J ↔ S.card ≤ J := by
  simp [small]

namespace Frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d r : ℕ} {n : Type*} [Fintype n]
  [DecidableEq n]
variable (F : Frame ι d r n) [NeZero d]

/-- `L_ν = Σ_{T,S ∈ small} (ν^{|S|}/ν^{|T|}) P_T 𝒯 P_S`. -/
def Lw (J : ℕ) (ν : ℝ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ T ∈ small r J, ∑ S ∈ small r J, ((ν ^ S.card / ν ^ T.card : ℝ) : ℂ) • F.B T S Y

/-- `Λ = Σ_{|S| ≤ J} μ^{-|S|} P_S`. -/
def Lam (J : ℕ) (μ : ℝ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ S ∈ small r J, ((1 / μ ^ S.card : ℝ) : ℂ) • F.PS S Y

lemma L1_eq (J : ℕ) (Y : Matrix ι ι ℂ) :
    F.Lw J 1 Y = F.PSset (small r J) (F.chan univ (F.PSset (small r J) Y)) := by
  unfold Lw PSset B
  simp only [one_pow, div_one, Complex.ofReal_one, one_smul, map_sum]

lemma PS_Lam (J : ℕ) (μ : ℝ) (S : Finset (Fin r)) (Y : Matrix ι ι ℂ) :
    F.PS S (F.Lam J μ Y) = if S ∈ small r J then ((1 / μ ^ S.card : ℝ) : ℂ) • F.PS S Y else 0 := by
  unfold Lam
  rw [map_sum]
  simp_rw [map_smul, F.PS_PS]
  simp only [smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]

lemma B_smul (T S : Finset (Fin r)) (c : ℂ) (Y : Matrix ι ι ℂ) :
    F.B T S (c • Y) = c • F.B T S Y := by
  unfold B; simp only [map_smul]

lemma B_add (T S : Finset (Fin r)) (Y Y' : Matrix ι ι ℂ) :
    F.B T S (Y + Y') = F.B T S Y + F.B T S Y' := by
  unfold B; simp only [map_add]

lemma B_Lam (J : ℕ) (μ : ℝ) (T S : Finset (Fin r)) (hS : S ∈ small r J) (Y : Matrix ι ι ℂ) :
    F.B T S (F.Lam J μ Y) = ((1 / μ ^ S.card : ℝ) : ℂ) • F.B T S Y := by
  unfold B
  rw [F.PS_Lam, if_pos hS, map_smul, map_smul]

lemma PS_B (T' T S : Finset (Fin r)) (Y : Matrix ι ι ℂ) :
    F.PS T' (F.B T S Y) = if T' = T then F.B T S Y else 0 := by
  unfold B; rw [F.PS_PS]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- `L_μ ∘ Λ = Λ ∘ L_1`. -/
lemma Lw_Lam (J : ℕ) {μ : ℝ} (hμ : μ ≠ 0) (Y : Matrix ι ι ℂ) :
    F.Lw J μ (F.Lam J μ Y) = F.Lam J μ (F.Lw J 1 Y) := by
  unfold Lw
  have h1 : ∀ T ∈ small r J, ∀ S ∈ small r J,
      ((μ ^ S.card / μ ^ T.card : ℝ) : ℂ) • F.B T S (F.Lam J μ Y)
        = ((1 / μ ^ T.card : ℝ) : ℂ) • F.B T S Y := by
    intro T _ S hS
    rw [F.B_Lam J μ T S hS, smul_smul, ← Complex.ofReal_mul]
    congr 2
    field_simp <;> ring
  rw [Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl (h1 T hT)]
  unfold Lam
  simp only [one_pow, div_one, Complex.ofReal_one, one_smul]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [← Finset.smul_sum]
  congr 1
  simp only [map_sum, F.PS_B]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_eq, if_pos hT]

lemma Lw_mem (J : ℕ) (ν : ℝ) (𝒜 : Submodule ℂ (Matrix ι ι ℂ))
    (h𝒜chan : ∀ z ∈ 𝒜, F.chan univ z ∈ 𝒜) (h𝒜P : ∀ S, ∀ z ∈ 𝒜, F.PS S z ∈ 𝒜)
    {z : Matrix ι ι ℂ} (hz : z ∈ 𝒜) : F.Lw J ν z ∈ 𝒜 :=
  Submodule.sum_mem _ fun T _ => Submodule.sum_mem _ fun S _ =>
    Submodule.smul_mem _ _ (h𝒜P T _ (h𝒜chan _ (h𝒜P S z hz)))

lemma Lam_mem (J : ℕ) (μ : ℝ) (𝒜 : Submodule ℂ (Matrix ι ι ℂ))
    (h𝒜P : ∀ S, ∀ z ∈ 𝒜, F.PS S z ∈ 𝒜) {z : Matrix ι ι ℂ} (hz : z ∈ 𝒜) : F.Lam J μ z ∈ 𝒜 :=
  Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (h𝒜P S z hz)

/-- **Step 3** of the proof of prop:block. -/
theorem step3 [Nonempty n] (J : ℕ) {μ ν c ε₂ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2)
    (hμν : μ ≤ ν) (hν : ν ≤ 1) (hε₂ : 0 ≤ ε₂)
    (hκ : F.kap (4 * (J + 1)) * Real.sqrt (((J + 1 : ℕ) : ℝ) * r) ≤ μ ^ 2)
    (𝒜 : Submodule ℂ (Matrix ι ι ℂ)) (h𝒜V : ∀ z ∈ 𝒜, F.V.Comm z)
    (h𝒜P : ∀ S, ∀ z ∈ 𝒜, F.PS S z ∈ 𝒜)
    (hH2 : ∀ S : Finset (Fin r), S.card ≤ J → ∀ z ∈ 𝒜, F.PS S z = z →
      hn (F.PS S (F.chan S z) - (c : ℂ) • z) ≤ ε₂ * hn z)
    {z : Matrix ι ι ℂ} (hz : z ∈ 𝒜) :
    hn (F.Lw J ν z - (c : ℂ) • F.PSset (small r J) z)
      ≤ ((r : ℝ) * F.cdeg (2 * J) + ε₂ + 8 * μ) * hn z := by
  set sm := small r J with hsm
  have hN : ∀ S ∈ sm, S.card ≤ J := fun S hS => mem_small.mp hS
  have hcD : (0 : ℝ) ≤ (r : ℝ) * F.cdeg (2 * J) :=
    mul_nonneg (Nat.cast_nonneg _) (F.cdeg_nonneg _)
  set ε₂' := (r : ℝ) * F.cdeg (2 * J) + ε₂ with hε₂'
  have hε₂'0 : 0 ≤ ε₂' := by positivity
  have hν0 : 0 < ν := lt_of_lt_of_le hμ0 hμν
  -- decomposition into the diagonal and the `(a,b)` groups
  set offs := ((range (J + 1)) ×ˢ (range (J + 1))).erase (0, 0) with hoffs
  set O : ℕ × ℕ → Matrix ι ι ℂ := fun p => ∑ T ∈ sm, ∑ S ∈ sm,
    if (S \ T).card = p.1 ∧ (T \ S).card = p.2
      then ((ν ^ S.card / ν ^ T.card : ℝ) : ℂ) • F.B T S z else 0 with hO
  have hdec := sum_decomp sm J hN (fun T S => ((ν ^ S.card / ν ^ T.card : ℝ) : ℂ) • F.B T S z)
  have hdw : ∀ S ∈ sm, ((ν ^ S.card / ν ^ S.card : ℝ) : ℂ) • F.B S S z = F.B S S z := by
    intro S _
    rw [div_self (pow_ne_zero _ hν0.ne'), Complex.ofReal_one, one_smul]
  have e : F.Lw J ν z - (c : ℂ) • F.PSset sm z
      = (∑ S ∈ sm, (F.B S S z - (c : ℂ) • F.PS S z)) + ∑ p ∈ offs, O p := by
    unfold Lw PSset
    rw [hdec, Finset.sum_congr rfl hdw, Finset.smul_sum, Finset.sum_sub_distrib]
    abel
  rw [e]
  refine (hn_add_le _ _).trans ?_
  -- the diagonal blocks
  have hterm : ∀ S ∈ sm, hn (F.B S S z - (c : ℂ) • F.PS S z) ≤ ε₂' * hn (F.PS S z) := by
    intro S hS
    set zS := F.PS S z
    have hzS𝒜 : zS ∈ 𝒜 := h𝒜P S z hz
    have hzSS : F.PS S zS = zS := F.PS_idem S z
    have hzS0 : zS ∈ F.deg 0 := F.deg0_of_VComm (h𝒜V _ hzS𝒜)
    have h1 := F.diag_replace S hzS0 hzSS (K := 2 * J) (by have := hN S hS; omega)
    have h2 := hH2 S (hN S hS) zS hzS𝒜 hzSS
    have eB : F.B S S z = F.PS S (F.chan univ zS) := rfl
    rw [eB]
    calc hn (F.PS S (F.chan univ zS) - (c : ℂ) • zS)
        = hn ((F.PS S (F.chan univ zS) - F.PS S (F.chan S zS))
            + (F.PS S (F.chan S zS) - (c : ℂ) • zS)) := by congr 1; abel
      _ ≤ hn (F.PS S (F.chan univ zS) - F.PS S (F.chan S zS))
            + hn (F.PS S (F.chan S zS) - (c : ℂ) • zS) := hn_add_le _ _
      _ ≤ (r : ℝ) * F.cdeg (2 * J) * hn zS + ε₂ * hn zS :=
          add_le_add h1 h2
      _ = ε₂' * hn zS := by rw [hε₂']; ring
  have horth : ∀ S ∈ sm, ∀ S' ∈ sm, S ≠ S' →
      trace ((F.B S S z - (c : ℂ) • F.PS S z)ᴴ * (F.B S' S' z - (c : ℂ) • F.PS S' z)) = 0 := by
    intro S _ S' _ h
    have e : ∀ S, F.B S S z - (c : ℂ) • F.PS S z
        = F.PS S (F.chan univ (F.PS S z) - (c : ℂ) • F.PS S z) := by
      intro S; rw [map_sub, map_smul, F.PS_idem]; rfl
    rw [e S, e S', F.trace_PS_PS h]
  have hD : hn (∑ S ∈ sm, (F.B S S z - (c : ℂ) • F.PS S z)) ≤ ε₂' * hn z := by
    apply hn_le_of_sq_le hε₂'0
    rw [hn_sum_sq_orth sm _ horth]
    calc ∑ S ∈ sm, hn (F.B S S z - (c : ℂ) • F.PS S z) ^ 2
        ≤ ∑ S ∈ sm, (ε₂' * hn (F.PS S z)) ^ 2 :=
          Finset.sum_le_sum fun S hS => pow_le_pow_left₀ (hn_nonneg _) (hterm S hS) 2
      _ = ε₂' ^ 2 * ∑ S ∈ sm, hn (F.PS S z) ^ 2 := by
          rw [Finset.mul_sum]; congr 1; funext S; ring
      _ ≤ ε₂' ^ 2 * hn z ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          rw [F.hn_sq_PS z]
          exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  -- the off-diagonal groups
  have hOp : ∀ p ∈ offs, hn (O p) ≤ μ ^ (p.1 + p.2) * hn z := by
    intro p _
    have hb := F.offdiag_bound sm (J + 1) (4 * (J + 1)) (fun S hS => (hN S hS).trans (by omega))
      (fun S hS T hT => by
        have := card_union_le S T; have := hN S hS; have := hN T hT; omega)
      (μ ^ 2) hκ (fun S T => ν ^ S.card / ν ^ T.card) (ν ^ p.1 / ν ^ p.2) (by positivity) p.1 p.2
      (fun S _ T _ hab => by
        show ν ^ S.card / ν ^ T.card = ν ^ p.1 / ν ^ p.2
        have h1 := card_sdiff_add_card_inter S T
        have h2 := card_sdiff_add_card_inter T S
        rw [inter_comm] at h2
        rw [← h1, ← h2, hab.1, hab.2, pow_add, pow_add]
        field_simp <;> ring)
      (h𝒜V z hz)
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (hn_nonneg _))
    -- `(ν^a/ν^b) μ^{2(a+b)} ≤ μ^{a+b}`
    have h1 : ν ^ p.1 / ν ^ p.2 ≤ 1 / μ ^ p.2 :=
      div_le_div₀ zero_le_one (pow_le_one₀ hν0.le hν) (pow_pos hμ0 _)
        (pow_le_pow_left₀ hμ0.le hμν _)
    calc ν ^ p.1 / ν ^ p.2 * (μ ^ 2) ^ (p.1 + p.2) ≤ 1 / μ ^ p.2 * (μ ^ 2) ^ (p.1 + p.2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = μ ^ (2 * p.1 + p.2) := by
          rw [← pow_mul]; field_simp <;> ring
      _ ≤ μ ^ (p.1 + p.2) :=
          pow_le_pow_of_le_one hμ0.le (by linarith) (by omega)
  have hOs : hn (∑ p ∈ offs, O p) ≤ 8 * μ * hn z := by
    refine (hn_sum_le _ _).trans ?_
    calc ∑ p ∈ offs, hn (O p) ≤ ∑ p ∈ offs, μ ^ (p.1 + p.2) * hn z := Finset.sum_le_sum hOp
      _ = (∑ p ∈ offs, μ ^ (p.1 + p.2)) * hn z := by rw [Finset.sum_mul]
      _ ≤ 8 * μ * hn z :=
          mul_le_mul_of_nonneg_right (offdiag_sum_le hμ0.le hμ J) (hn_nonneg _)
  calc hn (∑ S ∈ sm, (F.B S S z - (c : ℂ) • F.PS S z)) + hn (∑ p ∈ offs, O p)
      ≤ ε₂' * hn z + 8 * μ * hn z := add_le_add hD hOs
    _ = (ε₂' + 8 * μ) * hn z := by ring

/-- `‖L_ν z‖ ≤ ρ ‖z‖` on the adjoint component. -/
lemma Lw_le [Nonempty n] (J : ℕ) {μ ν c ε₂ ρ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2)
    (hμν : μ ≤ ν) (hν : ν ≤ 1) (hε₂ : 0 ≤ ε₂)
    (hκ : F.kap (4 * (J + 1)) * Real.sqrt (((J + 1 : ℕ) : ℝ) * r) ≤ μ ^ 2)
    (𝒜 : Submodule ℂ (Matrix ι ι ℂ)) (h𝒜V : ∀ z ∈ 𝒜, F.V.Comm z)
    (h𝒜P : ∀ S, ∀ z ∈ 𝒜, F.PS S z ∈ 𝒜)
    (hH2 : ∀ S : Finset (Fin r), S.card ≤ J → ∀ z ∈ 𝒜, F.PS S z = z →
      hn (F.PS S (F.chan S z) - (c : ℂ) • z) ≤ ε₂ * hn z)
    (hρ : |c| + ((r : ℝ) * F.cdeg (2 * J) + ε₂ + 8 * μ) ≤ ρ)
    {z : Matrix ι ι ℂ} (hz : z ∈ 𝒜) : hn (F.Lw J ν z) ≤ ρ * hn z := by
  have h := F.step3 J hμ0 hμ hμν hν hε₂ hκ 𝒜 h𝒜V h𝒜P hH2 hz
  have hP : hn ((c : ℂ) • F.PSset (small r J) z) ≤ |c| * hn z := by
    rw [hn_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (F.hn_PSset_le _ z) (abs_nonneg c)
  calc hn (F.Lw J ν z)
      = hn ((F.Lw J ν z - (c : ℂ) • F.PSset (small r J) z) + (c : ℂ) • F.PSset (small r J) z) := by
        congr 1; abel
    _ ≤ hn (F.Lw J ν z - (c : ℂ) • F.PSset (small r J) z)
          + hn ((c : ℂ) • F.PSset (small r J) z) := hn_add_le _ _
    _ ≤ ((r : ℝ) * F.cdeg (2 * J) + ε₂ + 8 * μ) * hn z
          + |c| * hn z := add_le_add h hP
    _ ≤ ρ * hn z := by nlinarith [hn_nonneg z]

end Frame

end Kpz.CurrentBound
