import Kpz.Lax.AuxRep

/-!
# Trace moments of the generators (lem:onesite(iv))

For any normalized trace `τ` (linear, `τ 1 = 1`, `τ(xy) = τ(yx)`) on an algebra carrying
`L : GlRel A d s` with `d ≥ 2`:

* `tau_g`: `τ(G_ab) = (s/d) δ_ab`;
* `tau_gg`: `τ(G_ab G_ce) = K₁ δ_ab δ_ce + K₂ δ_ae δ_bc` with `K₁ = s(s-1)/(d(d+1))`,
  `K₂ = s(s+d)/(d(d+1))`;
* `tau_QQ`: `τ(Q(Y^*) Q(Y)) = γ_s d⁻¹ Tr(Y^*Y)` for traceless `Y`, `γ_s = s(s+d)/(d+1)`
  (lem:onesite(iv)).

The proof uses only the relations of `GlRel` and the trace property (no representation theory):
weights (commutators with `G_zz`) kill all patterns except `δ_ab δ_ce` and `δ_ae δ_bc`; the
rank-one relation, one commutator identity and `Σ_c G_cc = s` fix the three remaining values.
The manuscript computes the same moments by counting compositions in the occupation basis.
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Matrix Finset

namespace Kpz.Lax

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s : ℕ} (L : GlRel A d s)
  (τ : A →ₗ[ℂ] ℂ) (hτ1 : τ 1 = 1) (hτc : ∀ x y, τ (x * y) = τ (y * x))

include hτc in
lemma tau_comm_zero (x y : A) : τ (x * y - y * x) = 0 := by
  rw [map_sub, hτc, sub_self]

include hτ1 hτc in
lemma tau_g [NeZero d] (a b : Fin d) : τ (L.g a b) = if a = b then (s : ℂ) / d else 0 := by
  have hdiag : ∀ a b : Fin d, τ (L.g a a) = τ (L.g b b) := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    · have := L.comm a b b a
      simp only [if_true] at this
      have h2 := tau_comm_zero τ hτc (L.g a b) (L.g b a)
      rw [this, map_sub, sub_eq_zero] at h2
      exact h2
  split_ifs with hab
  · subst hab
    have h := congrArg τ L.tr
    rw [map_sum, map_smul, hτ1, smul_eq_mul, mul_one] at h
    simp_rw [hdiag _ a] at h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    rw [← h]; field_simp
  · have := L.comm a a a b
    simp only [if_true, Ne.symm hab, if_false, sub_zero] at this
    have h2 := tau_comm_zero τ hτc (L.g a a) (L.g a b)
    rwa [this] at h2

/-- The weight of `G_ab G_ce` at the colour `z`. -/
def wt {d : ℕ} (a b c e z : Fin d) : ℂ :=
  (if z = a then 1 else 0) - (if b = z then 1 else 0) + (if z = c then 1 else 0)
    - (if e = z then 1 else 0)

include hτc in
lemma tau_wt (a b c e z : Fin d) : wt a b c e z * τ (L.g a b * L.g c e) = 0 := by
  have h : L.g z z * (L.g a b * L.g c e) - (L.g a b * L.g c e) * L.g z z
      = wt a b c e z • (L.g a b * L.g c e) := by
    have e1 : L.g z z * (L.g a b * L.g c e) - (L.g a b * L.g c e) * L.g z z
        = (L.g z z * L.g a b - L.g a b * L.g z z) * L.g c e
          + L.g a b * (L.g z z * L.g c e - L.g c e * L.g z z) := by noncomm_ring
    rw [e1, L.g_comm_g_same, L.g_comm_g_same, smul_mul_assoc, mul_smul_comm, ← add_smul]
    unfold wt; congr 1; ring
  have h2 := tau_comm_zero τ hτc (L.g z z) (L.g a b * L.g c e)
  rw [h, map_smul, smul_eq_mul] at h2
  exact h2

/-- `K₁ = s(s-1)/(d(d+1))`. -/
def K1 (d s : ℕ) : ℂ := (s : ℂ) * (s - 1) / ((d : ℂ) * (d + 1))

/-- `K₂ = s(s+d)/(d(d+1))`. -/
def K2 (d s : ℕ) : ℂ := (s : ℂ) * (s + d) / ((d : ℂ) * (d + 1))

include hτ1 hτc in
/-- `τ(G_ab G_ce) = K₁ δ_ab δ_ce + K₂ δ_ae δ_bc` (`d ≥ 2`). -/
theorem tau_gg (hd : 2 ≤ d) (a b c e : Fin d) :
    τ (L.g a b * L.g c e)
      = (if a = b ∧ c = e then K1 d s else 0) + (if a = e ∧ b = c then K2 d s else 0) := by
  haveI : NeZero d := ⟨by omega⟩
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  have tg := tau_g L τ hτ1 hτc
  -- (R): `t(a,c,c,a) = t(a,a,c,c) + s/d` for `a ≠ c`
  have hR : ∀ a c : Fin d, a ≠ c →
      τ (L.g a c * L.g c a) = τ (L.g a a * L.g c c) + (s : ℂ) / d := by
    intro a c hac
    have := L.rank1 a c c a
    simp only [if_true, hac, if_false, sub_zero] at this
    have h := congrArg τ this
    rw [map_sub, tg, if_pos rfl] at h
    rw [← h]; ring
  -- (E): `t(c,a,a,c) + t(a,a,c,c) = t(a,a,a,a)` for `a ≠ c`
  have hE : ∀ a c : Fin d, a ≠ c →
      τ (L.g c a * L.g a c) + τ (L.g a a * L.g c c) = τ (L.g a a * L.g a a) := by
    intro a c hac
    have c1 : L.g c a * L.g a a = L.g a a * L.g c a + L.g c a := by
      have := L.comm c a a a
      simp only [if_true, hac, if_false, sub_zero] at this
      exact sub_eq_iff_eq_add'.mp this
    have c2 : L.g c a * L.g a c = L.g a c * L.g c a + (L.g c c - L.g a a) := by
      have := L.comm c a a c
      simp only [if_true] at this
      exact sub_eq_iff_eq_add'.mp this
    have h : L.g c a * (L.g a a * L.g a c) - (L.g a a * L.g a c) * L.g c a
        = L.g c a * L.g a c + L.g a a * L.g c c - L.g a a * L.g a a := by
      calc _ = (L.g c a * L.g a a) * L.g a c - L.g a a * L.g a c * L.g c a := by noncomm_ring
        _ = L.g a a * (L.g c a * L.g a c) + L.g c a * L.g a c - L.g a a * L.g a c * L.g c a := by
            rw [c1]; noncomm_ring
        _ = _ := by rw [c2]; noncomm_ring
    have h2 := tau_comm_zero τ hτc (L.g c a) (L.g a a * L.g a c)
    rw [h, map_sub, map_add, sub_eq_zero] at h2
    exact h2
  -- (C): cyclicity
  have hC : ∀ a c : Fin d, τ (L.g a a * L.g c c) = τ (L.g c c * L.g a a) := fun a c => hτc _ _
  -- (S1): `Σ_c t(a,a,c,c) = s²/d`
  have hS : ∀ a : Fin d, ∑ c, τ (L.g a a * L.g c c) = (s : ℂ) * ((s : ℂ) / d) := by
    intro a
    rw [← map_sum, ← Finset.mul_sum, L.tr, mul_smul_comm, mul_one, map_smul, tg, if_pos rfl,
      smul_eq_mul]
  -- `t(a,a,c,c) = (α_a - s/d)/2` for `c ≠ a`
  have hβ : ∀ a c : Fin d, a ≠ c →
      τ (L.g a a * L.g c c) = (τ (L.g a a * L.g a a) - (s : ℂ) / d) / 2 := by
    intro a c hac
    have h1 := hE a c hac
    rw [hR c a (Ne.symm hac), hC c a] at h1
    rw [← h1]; ring
  -- `α_a = K₁ + K₂`
  have hα : ∀ a : Fin d, τ (L.g a a * L.g a a) = K1 d s + K2 d s := by
    intro a
    have h := hS a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
    rw [Finset.sum_congr rfl (fun c hc => hβ a c (Ne.symm (Finset.ne_of_mem_erase hc)))] at h
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h
    unfold K1 K2
    have hd2 : (d : ℂ) * (d + 1) ≠ 0 := mul_ne_zero hd0 hd1
    rw [← add_div, eq_div_iff hd2]
    have hs : (s : ℂ) = ((s : ℂ) / d) * d := by field_simp
    generalize (s : ℂ) / d = q at h hs
    rw [hs] at h ⊢
    linear_combination (2 * (d : ℂ)) * h
  have hK1 : ∀ a c : Fin d, a ≠ c → τ (L.g a a * L.g c c) = K1 d s := by
    intro a c hac
    rw [hβ a c hac, hα]
    unfold K1 K2
    field_simp <;> ring
  -- case analysis
  by_cases hA : a = b ∧ c = e
  · obtain ⟨rfl, rfl⟩ := hA
    by_cases hac : a = c
    · subst hac; rw [hα]; simp
    · rw [hK1 a c hac]; simp [hac]
  by_cases hB : a = e ∧ b = c
  · obtain ⟨rfl, rfl⟩ := hB
    have hab : a ≠ b := by intro h; exact hA ⟨h, h.symm⟩
    rw [hR a b hab, hK1 a b hab]
    simp only [hab, false_and, if_false, and_self, if_true, zero_add]
    unfold K1 K2; field_simp <;> ring
  rw [if_neg hA, if_neg hB, add_zero]
  have key : ∃ z, wt a b c e z ≠ 0 := by
    by_cases h1 : a = b
    · subst h1
      have hce : c ≠ e := fun h => hA ⟨rfl, h⟩
      refine ⟨c, ?_⟩
      unfold wt
      simp only [if_true, Ne.symm hce, if_false]
      by_cases hac : c = a
      · simp [hac]
      · simp [hac, Ne.symm hac]
    by_cases h2 : a = e
    · subst h2
      have hbc : b ≠ c := fun h => hB ⟨rfl, h⟩
      refine ⟨c, ?_⟩
      unfold wt
      simp only [if_true, hbc, if_false]
      by_cases hac : c = a
      · simp [hac]
      · simp [hac, Ne.symm hac]
    refine ⟨a, ?_⟩
    unfold wt
    simp only [if_true, h1, h2, Ne.symm h1, Ne.symm h2, if_false, sub_zero]
    by_cases hac : a = c
    · simp [hac]
    · simp [hac]
  obtain ⟨z, hz⟩ := key
  exact (mul_eq_zero.mp (tau_wt L τ hτc a b c e z)).resolve_left hz

include hτ1 hτc in
/-- lem:onesite(iv): `τ(Q(Y^*)Q(Y)) = γ_s d⁻¹ Tr(Y^*Y)` for traceless `Y`, `γ_s = s(s+d)/(d+1)`. -/
theorem tau_QQ (hd : 2 ≤ d) (Y : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0) :
    τ (L.Q Yᴴ * L.Q Y) = ((s : ℂ) * (s + d) / (d + 1)) * (d : ℂ)⁻¹ * trace (Yᴴ * Y) := by
  have hexp : τ (L.Q Yᴴ * L.Q Y)
      = ∑ a, ∑ b, ∑ c, ∑ e, Yᴴ a b * Y c e * τ (L.g a b * L.g c e) := by
    unfold GlRel.Q
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp_rw [smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  rw [hexp]
  simp_rw [tau_gg L τ hτ1 hτc hd, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  have h1 : ∑ a, ∑ b, ∑ c, ∑ e, (if a = b ∧ c = e then Yᴴ a b * Y c e * K1 d s else 0) = 0 := by
    have : ∀ a b, ∑ c, ∑ e, (if a = b ∧ c = e then Yᴴ a b * Y c e * K1 d s else 0)
        = if a = b then Yᴴ a a * K1 d s * trace Y else 0 := by
      intro a b
      split_ifs with hab
      · subst hab; simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [trace, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _; simp only [diag_apply]; ring
      · simp [hab]
    simp_rw [this, hY, mul_zero]
    simp
  rw [h1, zero_add]
  have h2 : ∀ a b, ∑ c, ∑ e, (if a = e ∧ b = c then Yᴴ a b * Y c e * K2 d s else 0)
      = Yᴴ a b * Y b a * K2 d s := by
    intro a b
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro e _ he; simp [Ne.symm he]
      · simp
    · intro c _ hc
      apply Finset.sum_eq_zero; intro e _
      simp [Ne.symm hc]
    · simp
  simp_rw [h2]
  rw [trace]
  simp only [diag_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  unfold K2
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  field_simp <;> ring

end Kpz.Lax
