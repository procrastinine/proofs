import Kpz.Fibre.SwapMeasures
import Kpz.Setting.SwapTail
import Kpz.Rows.Fibre
import Kpz.LaxChain.Floor
import Kpz.Fibre.Spectral

/-!
# Bond-independent lemmas for the fibre dynamics

The facts about `ℋ`, `𝒦_f` and fibres that the fibre dynamics of every bond uses
(`Kpz.Setting.Bond.Uf`, sec:fibers):

* the identity word `𝟙` is local and is the matrix `1` in every frame (`one_eq_emb`,
  `one_mem_HL`, `one_mem_Loc`);
* box tails from site tails (`norm_sub_EL_box`): if the site tails of `v` outside `[-N, N]`
  decay like `c e^{-n}`, then `‖v - E_{[-M,M]} v‖ ≤ 2c e^{N-M}`;
* a vector of `ℋ_0` with exponentially small box tails has a fibre at every `k`
  (`hasFib_of_box_tail`);
* the local vectors of `𝒦_f` are dense in `𝒦_f` (`exists_local_approx`, `dense_local_Kf`);
* the constant `c_k` of lem:ward: `e^{-ik} - 1 = i c_k`, `|c_k| = D_k` (`ck`, `norm_ck`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Fibre

open Kpz.Rows Kpz.Setting

variable {d : ℕ} [NeZero d]

/-! ### The identity word -/

lemma one_eq_emb (a : ℤ) (r : ℕ) : (Setting.one : Hs d) = emb a r 1 := by
  rw [← Fv_zero, emb_Fv, wd_zero]; rfl

lemma one_mem_HL (Λ : Set ℤ) : (Setting.one : Hs d) ∈ HL Λ := by
  intro w hw
  have hne : w ≠ 0 := by
    rintro rfl
    exact hw (by intro x hx; simp at hx)
  rw [Setting.one, ew_apply, if_neg hne]

lemma one_mem_Loc : (Setting.one : Hs d) ∈ Loc d := ⟨0, one_mem_HL _⟩

/-! ### Box tails from site tails -/

/-- The box `[-M, M]` together with everything outside `[-(M+j), M+j]`. -/
def LamB (M j : ℕ) : Set ℤ :=
  Iv (-(M : ℤ)) (2 * M + 1) ∪ (Iv (-((M + j : ℕ) : ℤ)) (2 * (M + j) + 1))ᶜ

lemma LamB_zero (M : ℕ) : LamB M 0 = Set.univ := by
  unfold LamB
  rw [Nat.add_zero]
  exact Set.union_compl_self _

lemma LamB_succ (M j : ℕ) :
    LamB M (j + 1) = (LamB M j ∩ Ns ((M + j + 1 : ℕ) : ℤ)) ∩ Ns (-((M + j + 1 : ℕ) : ℤ)) := by
  ext z
  simp only [LamB, Iv, Set.mem_union, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_inter_iff]
  push_cast
  omega

lemma LamB_inter (M j : ℕ) :
    LamB M j ∩ Iv (-((M + j : ℕ) : ℤ)) (2 * (M + j) + 1) = Iv (-(M : ℤ)) (2 * M + 1) := by
  ext z
  simp only [LamB, Iv, Set.mem_union, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_inter_iff]
  push_cast
  omega

lemma EL_univ (v : Hs d) : EL (Set.univ : Set ℤ) v = v :=
  EL_of_mem fun w hw => absurd (Set.subset_univ _) hw

/-- Site tails add up over the shells around a box. -/
lemma norm_sub_EL_LamB {v : Hs d} {c : ℝ} {N M : ℕ} (hNM : N ≤ M)
    (hsite : ∀ (n : ℕ) (y : ℤ), (y ≤ -(N : ℤ) - n ∨ (N : ℤ) + n ≤ y) →
      ‖v - EL (Ns y) v‖ ≤ c * Real.exp (-(n : ℝ))) (hc : 0 ≤ c) :
    ∀ j : ℕ, ‖v - EL (LamB M j) v‖
      ≤ 2 * c * Real.exp ((N : ℝ) - M) * (1 - Real.exp (-(j : ℝ))) := by
  intro j
  induction j with
  | zero => rw [LamB_zero, EL_univ, sub_self, norm_zero]; simp
  | succ j ih =>
    rw [LamB_succ]
    have h1 := Kpz.Setting.norm_sub_EL_inter (LamB M j ∩ Ns ((M + j + 1 : ℕ) : ℤ))
      (Ns (-((M + j + 1 : ℕ) : ℤ))) v
    have h2 := Kpz.Setting.norm_sub_EL_inter (LamB M j) (Ns ((M + j + 1 : ℕ) : ℤ)) v
    have h3 := hsite (M + j + 1 - N) ((M + j + 1 : ℕ) : ℤ) (Or.inr (by push_cast; omega))
    have h4 := hsite (M + j + 1 - N) (-((M + j + 1 : ℕ) : ℤ)) (Or.inl (by push_cast; omega))
    have e1 : (((M + j + 1 - N : ℕ) : ℕ) : ℝ) = (M : ℝ) + j + 1 - N := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1] at h3 h4
    have e2 : Real.exp (-((M : ℝ) + j + 1 - N))
        = Real.exp ((N : ℝ) - M) * Real.exp (-((j : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e2] at h3 h4
    have e3 : Real.exp (-(j : ℝ)) = Real.exp 1 * Real.exp (-((j : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : 0 ≤ c * Real.exp ((N : ℝ) - M) * Real.exp (-((j : ℝ) + 1)) := by positivity
    have e5 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [e5]
    rw [e3] at ih
    have h6 := mul_le_mul_of_nonneg_right he hp
    have h7 := h1.trans (add_le_add (h2.trans (add_le_add ih h3)) h4)
    refine h7.trans (le_of_sub_nonneg ?_)
    have e4 : 2 * c * Real.exp ((N : ℝ) - M) * (1 - Real.exp (-((j : ℝ) + 1)))
        - (2 * c * Real.exp ((N : ℝ) - M) * (1 - Real.exp 1 * Real.exp (-((j : ℝ) + 1)))
          + c * (Real.exp ((N : ℝ) - M) * Real.exp (-((j : ℝ) + 1)))
          + c * (Real.exp ((N : ℝ) - M) * Real.exp (-((j : ℝ) + 1))))
        = 2 * (Real.exp 1 * (c * Real.exp ((N : ℝ) - M) * Real.exp (-((j : ℝ) + 1)))
          - 2 * (c * Real.exp ((N : ℝ) - M) * Real.exp (-((j : ℝ) + 1)))) := by ring
    rw [e4]
    linarith

/-- **Box tails from site tails**: `‖v - E_{[-M,M]} v‖ ≤ 2c e^{N-M}`. -/
theorem norm_sub_EL_box {v : Hs d} {c : ℝ} {N M : ℕ} (hNM : N ≤ M)
    (hsite : ∀ (n : ℕ) (y : ℤ), (y ≤ -(N : ℤ) - n ∨ (N : ℤ) + n ≤ y) →
      ‖v - EL (Ns y) v‖ ≤ c * Real.exp (-(n : ℝ))) (hc : 0 ≤ c) :
    ‖v - EL (Iv (-(M : ℤ)) (2 * M + 1)) v‖ ≤ 2 * c * Real.exp ((N : ℝ) - M) := by
  have hstep : ∀ j : ℕ, ‖v - EL (Iv (-(M : ℤ)) (2 * M + 1)) v‖
      ≤ 2 * c * Real.exp ((N : ℝ) - M)
        + ‖v - EL (Iv (-((M + j : ℕ) : ℤ)) (2 * (M + j) + 1)) v‖ := by
    intro j
    have h1 := norm_sub_EL_LamB hNM hsite hc j
    have e : EL (Iv (-(M : ℤ)) (2 * M + 1)) v
        = EL (LamB M j) (EL (Iv (-((M + j : ℕ) : ℤ)) (2 * (M + j) + 1)) v) := by
      rw [Kpz.Setting.EL_EL_inter, LamB_inter]
    have e2 : v - EL (Iv (-(M : ℤ)) (2 * M + 1)) v
        = (v - EL (LamB M j) v)
          + EL (LamB M j) (v - EL (Iv (-((M + j : ℕ) : ℤ)) (2 * (M + j) + 1)) v) := by
      rw [e, map_sub]; abel
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_EL_le _ _))
    refine h1.trans ?_
    have h0 : 0 ≤ 2 * c * Real.exp ((N : ℝ) - M) := by positivity
    have h5 : 0 ≤ Real.exp (-(j : ℝ)) := (Real.exp_pos _).le
    nlinarith
  have hlim : Tendsto (fun j : ℕ => 2 * c * Real.exp ((N : ℝ) - M)
      + ‖v - EL (Iv (-((M + j : ℕ) : ℤ)) (2 * (M + j) + 1)) v‖) atTop
      (𝓝 (2 * c * Real.exp ((N : ℝ) - M) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h1 := (tendsto_EL_box v).comp (tendsto_add_atTop_nat M)
    have h2 : Tendsto (fun j : ℕ => M + j) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat M
    have h3 := (tendsto_EL_box v).comp h2
    have h4 := (tendsto_const_nhds (x := v)).sub h3
    rw [sub_self] at h4
    have h5 := h4.norm
    rw [norm_zero] at h5
    exact h5
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hstep

/-! ### Fibres of vectors with exponential box tails -/

/-- A vector of `ℋ_0` with exponentially small box tails has a fibre at every `k`. -/
theorem hasFib_of_box_tail (k : ℝ) {V : Hs d} (hV : V ∈ H0) {N : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ i : ℕ, ‖V - EL (Iv (-((N + i : ℕ) : ℤ)) (2 * (N + i) + 1)) V‖
      ≤ K * Real.exp (-1) ^ i) : ∃ c, HasFib k V c := by
  set P : ℕ → Hs d := fun i => EL (Iv (-((N + i : ℕ) : ℤ)) (2 * (N + i) + 1)) V with hP
  have hx0 : (0 : ℝ) ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hx1 : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  have hsub : ∀ i : ℕ, Iv (-((N + i : ℕ) : ℤ)) (2 * (N + i) + 1)
      ⊆ Iv (-((N + (i + 1) : ℕ) : ℤ)) (2 * (N + (i + 1)) + 1) := fun i =>
    Iv_subset (by push_cast; omega) (by push_cast; omega)
  have hDeq : ∀ i, P (i + 1) - P i
      = EL (Iv (-((N + (i + 1) : ℕ) : ℤ)) (2 * (N + (i + 1)) + 1)) (V - P i) := fun i => by
    rw [map_sub, hP]; simp only; rw [EL_EL_of_subset (hsub i)]
  have hD : ∀ i, P (i + 1) - P i
      ∈ HL (Iv (-((N + (i + 1) : ℕ) : ℤ)) (2 * (N + (i + 1)) + 1)) := fun i => by
    rw [hDeq]; exact EL_mem _ _
  have hD0 : ∀ i, P (i + 1) - P i ∈ H0 := fun i =>
    Submodule.sub_mem _ (EL_mem_H0 _ hV) (EL_mem_H0 _ hV)
  have hDn : ∀ i, ‖P (i + 1) - P i‖ ≤ K * Real.exp (-1) ^ i := fun i => by
    rw [hDeq]; exact (norm_EL_le _ _).trans (hbd i)
  have hgs := hasSum_succ_mul_geometric hx0 hx1
  have hms : HasSum (fun i : ℕ => Real.sqrt (2 * N + 3) * K * (((i : ℝ) + 1) * Real.exp (-1) ^ i))
      (Real.sqrt (2 * N + 3) * K * (1 / (1 - Real.exp (-1)) ^ 2)) := hgs.mul_left _
  have hsq : ∀ i : ℕ, Real.sqrt ((2 * (N + (i + 1)) + 1 : ℕ) : ℝ)
      ≤ Real.sqrt (2 * N + 3) * ((i : ℝ) + 1) := by
    intro i
    have hi : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    rw [← Real.sqrt_sq hi, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [mul_nonneg hN hi', mul_nonneg hi' hi', mul_nonneg (mul_nonneg hN hi') hi']
  have hb : ∀ i, Real.sqrt ((2 * (N + (i + 1)) + 1 : ℕ) : ℝ) * ‖P (i + 1) - P i‖
      ≤ Real.sqrt (2 * N + 3) * K * (((i : ℝ) + 1) * Real.exp (-1) ^ i) := fun i => by
    have h1 := mul_le_mul (hsq i) (hDn i) (norm_nonneg _) (by positivity)
    refine h1.trans (le_of_eq ?_)
    ring
  have hlim : Tendsto P atTop (𝓝 V) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun i : ℕ => K * Real.exp (-1) ^ i) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul K
      rwa [mul_zero] at this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h0
    rw [norm_sub_rev]; exact hbd i
  obtain ⟨c, hc1, -⟩ := hasFib_tail (k := k) hD hD0 (fun i => by omega) hms.summable hb hlim
  have hP0 : HasFib k (P 0) (fib k (P 0)) :=
    hasFib_local k (EL_mem _ _) (EL_mem_H0 _ hV)
  refine ⟨c + fib k (P 0), ?_⟩
  have := hc1.add hP0
  rwa [sub_add_cancel] at this

/-- The two phase conventions: `Kpz.Fibre.ph k (-m) = e^{-ikm} = Kpz.Setting.ph k m`. -/
lemma ph_eq (k : ℝ) (m : ℤ) : Kpz.Fibre.ph k (-m) = Kpz.Setting.ph k m := by
  unfold Kpz.Fibre.ph Kpz.Setting.ph
  congr 1; push_cast; ring

/-! ### Local vectors are dense in `𝒦_f` -/

lemma EL_mem_Kf (Λ : Set ℤ) {b : Hs d} (hb : b ∈ Kf d) : EL Λ b ∈ Kf d := by
  intro w hw
  by_cases h : SuppIn Λ w
  · rw [EL, cproj_apply_pos _ h]; exact hb w hw
  · rw [EL, cproj_apply_neg _ h]

/-- The local vectors of `𝒦_f` are dense in `𝒦_f`. -/
lemma exists_local_approx (b : Kf d) {ε : ℝ} (hε : 0 < ε) :
    ∃ b' : Kf d, (b' : Hs d) ∈ L0 d ∧ ‖b' - b‖ < ε := by
  have h1 := (Metric.tendsto_nhds.1 (tendsto_EL_box (b : Hs d))) ε hε
  obtain ⟨N, hN⟩ := h1.exists
  obtain ⟨B', hB'⟩ : ∃ B' : Hs d, B' = EL (Iv (-(N : ℤ)) (2 * N + 1)) (b : Hs d) := ⟨_, rfl⟩
  have hK : B' ∈ Kf d := by rw [hB']; exact EL_mem_Kf _ b.2
  have hL0 : B' ∈ L0 d := by
    rw [hB']; exact ⟨⟨N, EL_mem _ _⟩, EL_mem_H0 _ (Kf_le_H0 b.2)⟩
  refine ⟨⟨B', hK⟩, hL0, ?_⟩
  rw [Submodule.coe_norm, Submodule.coe_sub]
  show ‖B' - (b : Hs d)‖ < ε
  rw [hB', ← dist_eq_norm]; exact hN

lemma dense_local_Kf : Dense {a : Kf d | (a : Hs d) ∈ L0 d} := by
  rw [Metric.dense_iff]
  intro b r hr
  obtain ⟨b', hb', hbb⟩ := exists_local_approx b hr
  exact ⟨b', by rw [Metric.mem_ball, dist_eq_norm]; exact hbb, hb'⟩

/-! ### The constant of lem:ward -/

/-- `e^{-ik} - 1 = i c_k` with `c_k = i(1 - e^{-ik})` of lem:ward. -/
def ck (k : ℝ) : ℂ := Kpz.Setting.ph k 1 - 1

/-- `|c_k| = D_k` (lem:ward). -/
lemma norm_ck (k : ℝ) : ‖ck k‖ = Dk k := by
  have h : ‖ck k‖ ^ 2 = Dk k ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Kpz.Dk_sq]
    unfold ck
    rw [Complex.sub_re, Complex.sub_im, Kpz.Fibre.ph_re, Kpz.Fibre.ph_im]
    simp only [Int.cast_one, mul_one, Complex.one_re, Complex.one_im, sub_zero]
    nlinarith [Real.sin_sq_add_cos_sq k]
  exact (sq_eq_sq₀ (norm_nonneg _) (Kpz.Dk_nonneg k)).1 h

end Kpz.Fibre
