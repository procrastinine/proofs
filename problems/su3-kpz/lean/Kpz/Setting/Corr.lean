import Kpz.Inputs.PositiveDefinite
import Kpz.Setting.Charge
import Kpz.Setting.SwapCorr

/-!
# Correlation series for a general bond

The series `φ^{A,B}_k(t) = Σ_m e^{-ikm} ⟨A, U_t S^m B⟩` of lem:measures-everywhere
for the dynamics `η.U` of an arbitrary Hermitian bond `η : Bond d`, with the Lieb–Robinson rate
`32 M` of `Bond.exists_decay`. The bond-independent pieces (`L0`, the phase `ph`, the Fejér
average `fejer_nonneg`) are those of `Kpz/Setting/SwapCorr.lean`.

* `Bond.phi_summable`, `Bond.exists_phi_bound`, `Bond.continuous_phi`;
* `Bond.phi_add_*`, `Bond.phi_smul_*`, `Bond.phi_Sh_*`;
* `Bond.hasDerivAt_phi_right`, `Bond.hasDerivAt_phi_left`: `∂_t φ^{A,B} = i φ^{A,KB} = i φ^{KA,B}`;
* `Bond.phi_posdef`: `t ↦ φ^{B,B}_k(t)` is positive definite for every `k`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Matrix Finset Filter Topology Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.Inputs (IsPosDef)

variable {d : ℕ} [NeZero d]

/-- Termwise differentiation of a series with a uniform bound `C e^{a|t|} e^{-|m|}`. -/
lemma hasDerivAt_tsum_exp {g g' : ℤ → ℝ → ℂ} {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hd : ∀ m t, HasDerivAt (g m) (g' m t) t)
    (hb : ∀ m t, ‖g' m t‖ ≤ C * Real.exp (a * |t|) * Real.exp (-|(m : ℝ)|))
    (hs : Summable fun m => g m 0) (t : ℝ) :
    HasDerivAt (fun t => ∑' m, g m t) (∑' m, g' m t) t := by
  have ht : t ∈ Set.Ioo (-(|t| + 1)) (|t| + 1) := by
    rw [Set.mem_Ioo, ← abs_lt]; linarith
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun m : ℤ => C * Real.exp (a * (|t| + 1)) * Real.exp (-|(m : ℝ)|))
    (summable_exp_neg_abs.mul_left _) isOpen_Ioo isPreconnected_Ioo (fun m y _ => hd m y)
    (fun m y hy => ?_) (y₀ := 0)
    (by rw [Set.mem_Ioo]; constructor <;> linarith [abs_nonneg t]) hs ht
  refine (hb m y).trans ?_
  have hyT : |y| ≤ |t| + 1 := (abs_lt.2 hy).le
  have : Real.exp (a * |y|) ≤ Real.exp (a * (|t| + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hyT ha)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC) (Real.exp_pos _).le

namespace Bond

variable (η : Bond d)

/-- `φ^{A,B}_k(t) = Σ_m e^{-ikm} ⟨A, U_t S^m B⟩`. -/
def phi (A B : Hs d) (k t : ℝ) : ℂ := ∑' m : ℤ, ph k m * ⟪A, η.U t (Sh m B)⟫_ℂ

variable {A A' B B' : Hs d}

lemma exists_phi_bound (hA : A ∈ L0 d) (hB : B ∈ Loc d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k t : ℝ) (m : ℤ), ‖ph k m * ⟪A, η.U t (Sh m B)⟫_ℂ‖
      ≤ C * Real.exp (32 * η.M * |t|) * Real.exp (-|(m : ℝ)|) := by
  obtain ⟨C, hC, h⟩ := η.exists_decay hA.1 hA.2 hB
  refine ⟨C, hC, fun k t m => ?_⟩
  rw [norm_mul, norm_ph, one_mul]
  have := h t m
  rwa [sub_eq_add_neg, Real.exp_add, ← mul_assoc] at this

lemma corr_norm_summable (hA : A ∈ L0 d) (hB : B ∈ Loc d) (t : ℝ) :
    Summable fun m : ℤ => ‖⟪A, η.U t (Sh m B)⟫_ℂ‖ := by
  obtain ⟨C, hC, h⟩ := η.exists_phi_bound hA hB
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
    (summable_exp_neg_abs.mul_left (C * Real.exp (32 * η.M * |t|)))
  have := h 0 t m
  rwa [norm_mul, norm_ph, one_mul] at this

/-- Absolute convergence of the series (lem:measures-everywhere). -/
lemma phi_summable (hA : A ∈ L0 d) (hB : B ∈ Loc d) (k t : ℝ) :
    Summable fun m : ℤ => ph k m * ⟪A, η.U t (Sh m B)⟫_ℂ := by
  obtain ⟨C, hC, h⟩ := η.exists_phi_bound hA hB
  exact Summable.of_norm_bounded
    (g := fun m : ℤ => C * Real.exp (32 * η.M * |t|) * Real.exp (-|(m : ℝ)|))
    (summable_exp_neg_abs.mul_left _) (h k t)

/-- Joint continuity of `(k, t) ↦ φ^{A,B}_k(t)` (lem:measures-everywhere). -/
theorem continuous_phi (hA : A ∈ L0 d) (hB : B ∈ Loc d) :
    Continuous fun p : ℝ × ℝ => η.phi A B p.1 p.2 := by
  obtain ⟨C, hC, h⟩ := η.exists_phi_bound hA hB
  have hM := η.M_pos
  rw [continuous_iff_continuousAt]
  intro p
  have hopen : IsOpen {p' : ℝ × ℝ | |p'.2| < |p.2| + 1} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hcont : ContinuousOn (fun p' : ℝ × ℝ => η.phi A B p'.1 p'.2)
      {p' : ℝ × ℝ | |p'.2| < |p.2| + 1} := by
    unfold phi
    refine continuousOn_tsum
      (u := fun m : ℤ => C * Real.exp (32 * η.M * (|p.2| + 1)) * Real.exp (-|(m : ℝ)|))
      (fun m => ?_) (summable_exp_neg_abs.mul_left _) (fun m p' hp' => ?_)
    · refine Continuous.continuousOn (Continuous.mul ?_ ?_)
      · exact (continuous_ph m).comp continuous_fst
      · exact continuous_const.inner ((η.continuous_U (Sh m B)).comp continuous_snd)
    · refine (h p'.1 p'.2 m).trans ?_
      have hp'' : |p'.2| ≤ |p.2| + 1 := le_of_lt hp'
      have : Real.exp (32 * η.M * |p'.2|) ≤ Real.exp (32 * η.M * (|p.2| + 1)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hp'' (by positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC) (Real.exp_pos _).le
  exact hcont.continuousAt (hopen.mem_nhds (by show |p.2| < |p.2| + 1; linarith))

/-! ### Sesquilinearity and shifts -/

lemma phi_add_right (hA : A ∈ L0 d) (hB : B ∈ Loc d) (hB' : B' ∈ Loc d) (k t : ℝ) :
    η.phi A (B + B') k t = η.phi A B k t + η.phi A B' k t := by
  unfold phi
  rw [← (η.phi_summable hA hB k t).tsum_add (η.phi_summable hA hB' k t)]
  refine tsum_congr fun m => ?_
  rw [map_add, map_add, inner_add_right, mul_add]

lemma phi_add_left (hA : A ∈ L0 d) (hA' : A' ∈ L0 d) (hB : B ∈ Loc d) (k t : ℝ) :
    η.phi (A + A') B k t = η.phi A B k t + η.phi A' B k t := by
  unfold phi
  rw [← (η.phi_summable hA hB k t).tsum_add (η.phi_summable hA' hB k t)]
  refine tsum_congr fun m => ?_
  rw [inner_add_left, mul_add]

lemma phi_smul_right (c : ℂ) (A B : Hs d) (k t : ℝ) :
    η.phi A (c • B) k t = c * η.phi A B k t := by
  unfold phi
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [map_smul, map_smul, inner_smul_right]; ring

lemma phi_smul_left (c : ℂ) (A B : Hs d) (k t : ℝ) :
    η.phi (c • A) B k t = conj c * η.phi A B k t := by
  unfold phi
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [inner_smul_left]; ring

lemma phi_Sh_right (A B : Hs d) (n : ℤ) (k t : ℝ) :
    η.phi A (Sh n B) k t = conj (ph k n) * η.phi A B k t := by
  unfold phi
  rw [← tsum_mul_left,
    ← (Equiv.addRight n).tsum_eq (fun m => conj (ph k n) * (ph k m * ⟪A, η.U t (Sh m B)⟫_ℂ))]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight]
  rw [Sh_add, ph_add]
  have := ph_conj_mul k n
  calc ph k m * ⟪A, η.U t (Sh (m + n) B)⟫_ℂ
      = (conj (ph k n) * ph k n) * (ph k m * ⟪A, η.U t (Sh (m + n) B)⟫_ℂ) := by
        rw [this, one_mul]
    _ = _ := by ring

lemma phi_Sh_left (A B : Hs d) (n : ℤ) (k t : ℝ) :
    η.phi (Sh n A) B k t = ph k n * η.phi A B k t := by
  unfold phi
  rw [← tsum_mul_left,
    ← (Equiv.addRight n).tsum_eq (fun m => ph k m * ⟪Sh n A, η.U t (Sh m B)⟫_ℂ)]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight]
  have e : ⟪Sh n A, η.U t (Sh (m + n) B)⟫_ℂ = ⟪A, η.U t (Sh m B)⟫_ℂ := by
    rw [inner_Sh_left, ← η.U_Sh, Sh_add]
    have : -n + (m + n) = m := by ring
    rw [this]
  rw [e, ph_add]; ring

/-! ### Time derivatives -/

lemma hasDerivAt_corr_right (A : Hs d) (hB : B ∈ Loc d) (m : ℤ) (t : ℝ) :
    HasDerivAt (fun t => ⟪A, η.U t (Sh m B)⟫_ℂ)
      (Complex.I * ⟪A, η.U t (Sh m (η.Kfun B))⟫_ℂ) t := by
  have h' : HasDerivAt (fun t => η.U t (Sh m B)) (η.U t (Complex.I • η.Kfun (Sh m B))) t :=
    η.hasDerivAt_U (⟨Sh m B, Sh_mem_Loc hB m⟩ : Loc d) t
  have h2 := (hasDerivAt_const t A).inner ℂ h'
  have e : ⟪A, η.U t (Complex.I • η.Kfun (Sh m B))⟫_ℂ + ⟪(0 : Hs d), η.U t (Sh m B)⟫_ℂ
      = Complex.I * ⟪A, η.U t (Sh m (η.Kfun B))⟫_ℂ := by
    rw [inner_zero_left, add_zero, map_smul, inner_smul_right, η.Kfun_Sh_loc hB]
  rw [← e]; exact h2

lemma hasDerivAt_corr_left (hA : A ∈ Loc d) (B : Hs d) (m : ℤ) (t : ℝ) :
    HasDerivAt (fun t => ⟪A, η.U t (Sh m B)⟫_ℂ)
      (Complex.I * ⟪η.Kfun A, η.U t (Sh m B)⟫_ℂ) t := by
  have h' : HasDerivAt (fun s => η.U s A) (η.U (-t) (Complex.I • η.Kfun A)) (-t) :=
    η.hasDerivAt_U (⟨A, hA⟩ : Loc d) (-t)
  have h1 : HasDerivAt (fun t : ℝ => η.U (-t) A) ((-1 : ℝ) • η.U (-t) (Complex.I • η.Kfun A))
      t := h'.scomp t (hasDerivAt_neg t)
  have h2 := h1.inner ℂ (hasDerivAt_const t (Sh m B))
  have e1 : (fun t => ⟪A, η.U t (Sh m B)⟫_ℂ) = fun t => ⟪η.U (-t) A, Sh m B⟫_ℂ := by
    funext s; rw [η.inner_U_left, neg_neg]
  have e2 : ⟪η.U (-t) A, (0 : Hs d)⟫_ℂ
        + ⟪(-1 : ℝ) • η.U (-t) (Complex.I • η.Kfun A), Sh m B⟫_ℂ
      = Complex.I * ⟪η.Kfun A, η.U t (Sh m B)⟫_ℂ := by
    rw [inner_zero_right, zero_add, neg_one_smul, inner_neg_left, map_smul, inner_smul_left,
      η.inner_U_left, neg_neg, Complex.conj_I]; ring
  rw [e1, ← e2]; exact h2

/-- `∂_t φ^{A,B}_k(t) = i φ^{A,KB}_k(t)`. -/
theorem hasDerivAt_phi_right (hA : A ∈ L0 d) (hB : B ∈ Loc d) (k t : ℝ) :
    HasDerivAt (fun t => η.phi A B k t) (Complex.I * η.phi A (η.Kfun B) k t) t := by
  obtain ⟨C, hC, h⟩ := η.exists_phi_bound hA (η.Kfun_mem_Loc hB)
  have := hasDerivAt_tsum_exp (g := fun m t => ph k m * ⟪A, η.U t (Sh m B)⟫_ℂ)
    (g' := fun m t => ph k m * (Complex.I * ⟪A, η.U t (Sh m (η.Kfun B))⟫_ℂ)) hC
    (a := 32 * η.M) (by have := η.M_pos; positivity)
    (fun m t => (η.hasDerivAt_corr_right A hB m t).const_mul (ph k m))
    (fun m t => by
      have := h k t m
      rw [norm_mul] at this ⊢
      rw [norm_mul, Complex.norm_I, one_mul]; exact this)
    (η.phi_summable hA hB k 0) t
  have e : (∑' m : ℤ, ph k m * (Complex.I * ⟪A, η.U t (Sh m (η.Kfun B))⟫_ℂ))
      = Complex.I * η.phi A (η.Kfun B) k t := by
    unfold phi
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    ring
  rw [← e]; exact this

/-- `∂_t φ^{A,B}_k(t) = i φ^{KA,B}_k(t)`. -/
theorem hasDerivAt_phi_left (hA : A ∈ L0 d) (hKA : η.Kfun A ∈ L0 d) (hB : B ∈ Loc d)
    (k t : ℝ) :
    HasDerivAt (fun t => η.phi A B k t) (Complex.I * η.phi (η.Kfun A) B k t) t := by
  obtain ⟨C, hC, h⟩ := η.exists_phi_bound hKA hB
  have := hasDerivAt_tsum_exp (g := fun m t => ph k m * ⟪A, η.U t (Sh m B)⟫_ℂ)
    (g' := fun m t => ph k m * (Complex.I * ⟪η.Kfun A, η.U t (Sh m B)⟫_ℂ)) hC
    (a := 32 * η.M) (by have := η.M_pos; positivity)
    (fun m t => (η.hasDerivAt_corr_left hA.1 B m t).const_mul (ph k m))
    (fun m t => by
      have := h k t m
      rw [norm_mul] at this ⊢
      rw [norm_mul, Complex.norm_I, one_mul]; exact this)
    (η.phi_summable hA hB k 0) t
  have e : (∑' m : ℤ, ph k m * (Complex.I * ⟪η.Kfun A, η.U t (Sh m B)⟫_ℂ))
      = Complex.I * η.phi (η.Kfun A) B k t := by
    unfold phi
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    ring
  rw [← e]; exact this

/-! ### Positive definiteness -/

/-- **`t ↦ φ^{B,B}_k(t)` is positive definite for every `k`** (lem:measures-everywhere):
`Σ_{ij} z_i \bar z_j φ_k(t_i - t_j) = Σ_m e^{-ikm} ⟨w, S^m w⟩ ≥ 0` with
`w = Σ_i z_i U_{t_i} B`, by the Fejér average `Kpz.Setting.fejer_nonneg`. -/
theorem phi_posdef (hB : B ∈ L0 d) (k : ℝ) : IsPosDef (fun t => η.phi B B k t) := by
  intro n z t
  set w : Hs d := ∑ i, z i • η.U (t i) B with hw
  have hinner : ∀ m : ℤ, ⟪w, Sh m w⟫_ℂ
      = ∑ i, ∑ j, z i * conj (z j) * ⟪B, η.U (t i - t j) (Sh m B)⟫_ℂ := by
    intro m
    simp only [hw]
    rw [sum_inner]
    simp_rw [map_sum, inner_sum, map_smul, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← η.U_Sh, η.inner_U_left, ← η.U_add]
    have : -t j + t i = t i - t j := by ring
    rw [this]; ring
  have hs : Summable fun m : ℤ => ‖⟪w, Sh m w⟫_ℂ‖ := by
    have hb : Summable fun m : ℤ => ∑ i, ∑ j,
        ‖z i * conj (z j)‖ * ‖⟪B, η.U (t i - t j) (Sh m B)⟫_ℂ‖ :=
      summable_sum fun i _ => summable_sum fun j _ =>
        (η.corr_norm_summable hB hB.1 (t i - t j)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hb
    rw [hinner]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
  have hsm : ∀ i j, Summable fun m : ℤ =>
      z i * conj (z j) * (ph k m * ⟪B, η.U (t i - t j) (Sh m B)⟫_ℂ) :=
    fun i j => (η.phi_summable hB hB.1 k (t i - t j)).mul_left _
  have hmain : ∑ i, ∑ j, z i * conj (z j) * η.phi B B k (t i - t j)
      = ∑' m : ℤ, ph k m * ⟪w, Sh m w⟫_ℂ := by
    calc ∑ i, ∑ j, z i * conj (z j) * η.phi B B k (t i - t j)
        = ∑ i, ∑ j, ∑' m : ℤ,
            z i * conj (z j) * (ph k m * ⟪B, η.U (t i - t j) (Sh m B)⟫_ℂ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          unfold phi; rw [tsum_mul_left]
      _ = ∑ i, ∑' m : ℤ, ∑ j,
            z i * conj (z j) * (ph k m * ⟪B, η.U (t i - t j) (Sh m B)⟫_ℂ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Summable.tsum_finsetSum (fun j _ => hsm i j)]
      _ = ∑' m : ℤ, ∑ i, ∑ j,
            z i * conj (z j) * (ph k m * ⟪B, η.U (t i - t j) (Sh m B)⟫_ℂ) := by
          rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hsm i j)]
      _ = ∑' m : ℤ, ph k m * ⟪w, Sh m w⟫_ℂ := by
          refine tsum_congr fun m => ?_
          rw [hinner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  rw [hmain]
  exact fejer_nonneg k hs

end Bond

end Kpz.Setting
