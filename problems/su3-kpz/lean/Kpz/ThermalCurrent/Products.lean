import Kpz.ThermalCurrent.Cut

/-!
# Products of thermal rows

Averaging and composing the operators also averages and composes their
transported spins. In particular the resulting product has one cut
satisfying the exact flux equation. The factors need not commute with
each other.
-/

noncomputable section

namespace Kpz.ThermalCurrent.Cut

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : ℝ → H →L[ℂ] H} {x : H}

/-- The empty row. -/
def unit (V : ℝ → H →L[ℂ] H) (x : H) : Cut V x where
  T := 1
  b := 0
  contraction := ContinuousLinearMap.norm_id_le
  commute _ := by simp
  flux t := by simpa using hasDerivAt_const t (0 : H)

/-- Composition changes the transported spin by the first row applied to
the transported spin of the second row. -/
def comp (L R : Cut V x) : Cut V x where
  T := L.T * R.T
  b := L.b + L.T R.b
  contraction := by
    refine (norm_mul_le _ _).trans ?_
    simpa using mul_le_mul L.contraction R.contraction (norm_nonneg _) zero_le_one
  commute t := by rw [mul_assoc, R.commute, ← mul_assoc, L.commute, mul_assoc]
  flux t := by
    have e (u : ℝ) (v : H) : L.T (V u v) = V u (L.T v) := by
      rw [← mul_apply_eq_comp, L.commute, mul_apply_eq_comp]
    have h : HasDerivAt (fun u => L.T (V u R.b)) (L.T (V t (R.T x - x))) t :=
      (L.T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (R.flux t)
    simp_rw [e] at h
    convert (L.flux t).add h using 1
    · ext u; simp
    · rw [← map_add, map_sub L.T, mul_apply_eq_comp]
      congr 1
      abel

lemma comp_bound (L R : Cut V x) : ‖(L.comp R).b‖ ≤ ‖L.b‖ + ‖R.b‖ :=
  (norm_add_le _ _).trans (add_le_add_right
    (norm_apply_le_of_norm_le_one L.T L.contraction _) _)

/-- A cost estimate for a specified row operator. -/
def Costed (V : ℝ → H →L[ℂ] H) (x : H) (T : H →L[ℂ] H) (C : ℝ) : Prop :=
  ∃ R : Cut V x, R.T = T ∧ ‖R.b‖ ≤ C

lemma Costed.mul {S T : H →L[ℂ] H} {A B : ℝ}
    (hS : Costed V x S A) (hT : Costed V x T B) : Costed V x (S*T) (A+B) := by
  obtain ⟨L,rfl,hL⟩ := hS
  obtain ⟨R,rfl,hR⟩ := hT
  exact ⟨L.comp R, rfl, (L.comp_bound R).trans (add_le_add hL hR)⟩

omit [CompleteSpace H] in
lemma costed_one (V : ℝ → H →L[ℂ] H) (x : H) : Costed V x 1 0 :=
  ⟨unit V x, rfl, le_of_eq (norm_zero)⟩

lemma costed_pow (R : Cut V x) (n : ℕ) : Costed V x (R.T ^ n) (n * ‖R.b‖) := by
  induction n with
  | zero => simpa using costed_one V x
  | succ n ih =>
    have h : Costed V x R.T ‖R.b‖ := ⟨R,rfl,le_rfl⟩
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

lemma costed_mean (R : Cut V x) (N : ℕ) (hn : 1 ≤ N) :
    Costed V x (fejer R.T N) (N * ‖R.b‖) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  choose S hs hb using R.costed_pow
  let b := (N:ℂ)⁻¹ • ∑ n ∈ Finset.range N, (S n).b
  have he : fejer R.T N x - x =
      (N:ℂ)⁻¹ • ∑ n ∈ Finset.range N, ((S n).T x - x) := by
    simp only [hs, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_range,
      fejer, smul_apply, sum_apply]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn'.ne'),
      one_smul]
  refine ⟨⟨fejer R.T N, b, norm_fejer_le_one _ R.contraction N hn,
    fun t => (commute_fejer (show Commute (V t) R.T from (R.commute t).symm) N).symm.eq,
    ?_⟩, rfl, ?_⟩
  · intro t
    simp only [he, b, map_smul, map_sum]
    exact (HasDerivAt.fun_sum (u := Finset.range N) (fun n _ => (S n).flux t)).const_smul _
  · change ‖b‖ ≤ _
    unfold b
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (N:ℝ)⁻¹ * ∑ _ ∈ Finset.range N, (N:ℝ) * ‖R.b‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n h => (hb n).trans ?_)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp h).le)
          (norm_nonneg _)
      _ = _ := by simp [hn'.ne', ← mul_assoc]

theorem costed_product (R : ℕ → Cut V x) {C : ℝ}
    (hb : ∀ s : ℕ, 1 ≤ s → ‖(R s).b‖ ≤ C * (s:ℝ)^2)
    {G : List (ℕ × ℕ)} (valid : Valid G) :
    Costed V x (prodOp (fun s => (R s).T) G) (C * cost G) := by
  induction G with
  | nil => simpa [prodOp,cost] using costed_one V x
  | cons p G ih =>
    obtain ⟨hs,hn⟩ := valid p (by simp)
    have hG : Valid G := fun q h => valid q (List.mem_cons_of_mem p h)
    obtain ⟨S,he,hl⟩ := ((R p.1).costed_mean p.2 hn).mul (ih hG)
    refine ⟨S,he,hl.trans ?_⟩
    rw [cost_cons]
    push_cast
    refine (add_le_add_left (mul_le_mul_of_nonneg_left (hb p.1 hs) (Nat.cast_nonneg p.2)) _).trans ?_
    exact le_of_eq (by ring)

end Kpz.ThermalCurrent.Cut
