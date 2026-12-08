import Kpz.LaxChain.Interface
import Kpz.CurrentBound.Fejer

/-!
# Consequences of the fibre fields

* Operators: contractions and their powers, Fejér averages and products of Fejér averages are
  contractions; Fejér products commute with every operator commuting with the rows; `cost`.
* For an `LFibre`: spectral projections are contractions, Fejér products commute with the rows
  and the spectral projections, prop:window for powers, **eq:telescope-G**
  `‖E_v(k)(1-G(k))x_k‖ ≤ C_W B(G) v` for products whose factors have `s ≥ s₀`, and
  `‖x_k‖² = ι`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Kpz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Ops

lemma norm_apply_le_of_norm_le_one (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) (y : H) : ‖A y‖ ≤ ‖y‖ := by
  have := A.le_of_opNorm_le hA y
  rwa [one_mul] at this

/-- Powers of a contraction are contractions. -/
lemma norm_pow_le_one (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (n : ℕ) : ‖T ^ n‖ ≤ 1 := by
  induction n with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ']
    calc ‖T * T ^ n‖ ≤ ‖T‖ * ‖T ^ n‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by ring

lemma norm_fejer_le_one (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    ‖fejer T N‖ ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold fejer
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, T ^ n‖
      ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖T ^ n‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (1 : ℝ) := by
        gcongr with n _; exact norm_pow_le_one T hT n
    _ = 1 := by simp [hN'.ne']

lemma commute_fejer {A T : H →L[ℂ] H} (h : Commute A T) (N : ℕ) : Commute A (fejer T N) := by
  unfold fejer
  exact (Commute.sum_right _ _ _ fun n _ => h.pow_right n).smul_right _

lemma commute_prodOp {A : H →L[ℂ] H} {T : ℕ → H →L[ℂ] H} (G : List (ℕ × ℕ))
    (h : ∀ p ∈ G, Commute A (T p.1)) : Commute A (prodOp T G) := by
  induction G with
  | nil => exact Commute.one_right A
  | cons p G ih =>
    simp only [prodOp]
    exact (commute_fejer (h p (by simp)) p.2).mul_right
      (ih fun q hq => h q (List.mem_cons_of_mem p hq))

lemma norm_prodOp_le_one (T : ℕ → H →L[ℂ] H) (hT : ∀ s, 1 ≤ s → ‖T s‖ ≤ 1)
    (G : List (ℕ × ℕ)) (hG : Valid G) : ‖prodOp T G‖ ≤ 1 := by
  induction G with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons p G ih =>
    have hp := hG p (by simp)
    have hG' : Valid G := fun q hq => hG q (List.mem_cons_of_mem p hq)
    simp only [prodOp]
    calc ‖fejer (T p.1) p.2 * prodOp T G‖ ≤ ‖fejer (T p.1) p.2‖ * ‖prodOp T G‖ :=
          norm_mul_le _ _
      _ ≤ 1 * 1 := by
          gcongr
          · exact norm_fejer_le_one _ (hT _ hp.1) _ hp.2
          · exact ih hG'
      _ = 1 := by ring

lemma cost_cons (p : ℕ × ℕ) (G : List (ℕ × ℕ)) : cost (p :: G) = p.2 * p.1 ^ 2 + cost G := by
  simp [cost]

lemma le_cost_of_mem {G : List (ℕ × ℕ)} (hG : Valid G) {p : ℕ × ℕ} (hp : p ∈ G) :
    p.1 ≤ cost G := by
  induction G with
  | nil => simp at hp
  | cons q G ih =>
    rw [cost_cons]
    rcases List.mem_cons.mp hp with h | h
    · subst h
      have := hG p (by simp)
      calc p.1 ≤ p.1 ^ 2 := by nlinarith [this.1]
        _ ≤ p.2 * p.1 ^ 2 := Nat.le_mul_of_pos_left _ this.2
        _ ≤ _ := Nat.le_add_right _ _
    · exact (ih (fun r hr => hG r (List.mem_cons_of_mem q hr)) h).trans (Nat.le_add_left _ _)

end Ops

end Kpz

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxChain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace LFibre

variable {c : LConsts} {k : ℝ} {I S : Measure ℝ} (F : LFibre c H k I S)

lemma P_idem (B : Set ℝ) (hB : MeasurableSet B) : F.P B * F.P B = F.P B := by
  rw [← F.P_inter B B hB hB, inter_self]

lemma norm_P_apply_le (B : Set ℝ) (hB : MeasurableSet B) (y : H) : ‖F.P B y‖ ≤ ‖y‖ := by
  have h1 : ⟪F.P B y, F.P B y⟫_ℂ = ⟪F.P B y, y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, F.P_adj B hB, ← ContinuousLinearMap.mul_apply,
      F.P_idem B hB]
  have h2 : ‖F.P B y‖ ^ 2 ≤ ‖F.P B y‖ * ‖y‖ := by
    rw [← @inner_self_eq_norm_sq ℂ, h1]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg (F.P B y)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

lemma norm_P_le (B : Set ℝ) (hB : MeasurableSet B) : ‖F.P B‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    simpa using F.norm_P_apply_le B hB y

/-- `E_v(k) = 1_{[-v,v]}(K(k))`. -/
def E (v : ℝ) : H →L[ℂ] H := F.P (Icc (-v) v)

lemma commute_T_E (s : ℕ) (hs : 1 ≤ s) (v : ℝ) : Commute (F.T s) (F.E v) :=
  F.TP_comm s _ hs measurableSet_Icc

lemma commute_T_prodOp (s : ℕ) (hs : 1 ≤ s) (G : List (ℕ × ℕ)) (hG : c.LValid G) :
    Commute (F.T s) (prodOp F.T G) :=
  commute_prodOp G fun p hp => F.T_comm s p.1 hs (hG.valid p hp).1

lemma commute_E_prodOp (v : ℝ) (G : List (ℕ × ℕ)) (hG : c.LValid G) :
    Commute (F.E v) (prodOp F.T G) :=
  commute_prodOp G fun p hp => (F.commute_T_E p.1 (hG.valid p hp).1 v).symm

/-- prop:window for powers: `‖E_v(1-T^n)x‖ ≤ C_W n s² v` for `s ≥ s₀`. -/
lemma window_pow (s : ℕ) (hs : c.s0 ≤ s) (v : ℝ) (hv : 0 < v) (n : ℕ) :
    ‖F.E v (F.x - (F.T s ^ n) F.x)‖ ≤ c.CW * n * (s : ℝ) ^ 2 * v := by
  have hs1 : 1 ≤ s := c.one_le_s0.trans hs
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : F.x - (F.T s ^ (n + 1)) F.x
        = (F.x - (F.T s ^ n) F.x) + (F.T s ^ n) (F.x - F.T s F.x) := by
      rw [map_sub, ← ContinuousLinearMap.mul_apply, ← pow_succ]
      abel
    have hcomm : F.E v * F.T s ^ n = F.T s ^ n * F.E v :=
      ((F.commute_T_E s hs1 v).pow_left n).symm.eq
    rw [hsplit, map_add]
    have h2 : ‖F.E v ((F.T s ^ n) (F.x - F.T s F.x))‖ ≤ c.CW * (s : ℝ) ^ 2 * v := by
      rw [← ContinuousLinearMap.mul_apply, hcomm, ContinuousLinearMap.mul_apply]
      calc ‖(F.T s ^ n) (F.E v (F.x - F.T s F.x))‖ ≤ ‖F.E v (F.x - F.T s F.x)‖ :=
            norm_apply_le_of_norm_le_one _ (norm_pow_le_one _ (F.T_norm s hs1) n) _
        _ ≤ _ := F.window s v hs hv
    calc _ ≤ ‖F.E v (F.x - (F.T s ^ n) F.x)‖ + ‖F.E v ((F.T s ^ n) (F.x - F.T s F.x))‖ :=
          norm_add_le _ _
      _ ≤ c.CW * n * (s : ℝ) ^ 2 * v + c.CW * (s : ℝ) ^ 2 * v := add_le_add ih h2
      _ = _ := by push_cast; ring

/-- One Fejér average: `‖E_v(1-F_{s,N})x‖ ≤ C_W N s² v` for `s ≥ s₀`. -/
lemma window_fejer (s : ℕ) (hs : c.s0 ≤ s) (v : ℝ) (hv : 0 < v) (N : ℕ) (hN : 1 ≤ N) :
    ‖F.E v (F.x - fejer (F.T s) N F.x)‖ ≤ c.CW * N * (s : ℝ) ^ 2 * v := by
  have hCW := c.CW_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : F.x - fejer (F.T s) N F.x
      = ((N : ℂ)⁻¹) • ∑ n ∈ Finset.range N, (F.x - (F.T s ^ n) F.x) := by
    rw [Finset.sum_sub_distrib, smul_sub]
    simp only [Finset.sum_const, Finset.card_range, fejer, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hN'.ne'),
      one_smul]
  rw [hx, map_smul, map_sum, norm_smul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, F.E v (F.x - (F.T s ^ n) F.x)‖
      ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, c.CW * n * (s : ℝ) ^ 2 * v := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        exact F.window_pow s hs v hv n
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, c.CW * N * (s : ℝ) ^ 2 * v := by
        gcongr with n hn
        exact_mod_cast (Finset.mem_range.mp hn).le
    _ = _ := by simp [hN'.ne']

/-- **eq:telescope-G**: `‖E_v(k)(1-G(k))x_k‖ ≤ C_W B(G) v`. -/
theorem telescope (v : ℝ) (hv : 0 < v) (G : List (ℕ × ℕ)) (hG : c.LValid G) :
    ‖F.E v (F.x - prodOp F.T G F.x)‖ ≤ c.CW * (cost G : ℝ) * v := by
  induction G with
  | nil => simp [prodOp, cost]
  | cons p G ih =>
    have hp := hG p (by simp)
    have hp1 : 1 ≤ p.1 := c.one_le_s0.trans hp.1
    have hG' : c.LValid G := hG.tail
    have hsplit : F.x - prodOp F.T (p :: G) F.x
        = (F.x - fejer (F.T p.1) p.2 F.x) + fejer (F.T p.1) p.2 (F.x - prodOp F.T G F.x) := by
      simp only [prodOp, ContinuousLinearMap.mul_apply, map_sub]
      abel
    have hcomm : F.E v * fejer (F.T p.1) p.2 = fejer (F.T p.1) p.2 * F.E v :=
      (commute_fejer (F.commute_T_E p.1 hp1 v).symm p.2).eq
    rw [hsplit, map_add]
    have h2 : ‖F.E v (fejer (F.T p.1) p.2 (F.x - prodOp F.T G F.x))‖
        ≤ ‖F.E v (F.x - prodOp F.T G F.x)‖ := by
      rw [← ContinuousLinearMap.mul_apply, hcomm, ContinuousLinearMap.mul_apply]
      exact norm_apply_le_of_norm_le_one _ (norm_fejer_le_one _ (F.T_norm _ hp1) _ hp.2) _
    calc _ ≤ ‖F.E v (F.x - fejer (F.T p.1) p.2 F.x)‖
          + ‖F.E v (fejer (F.T p.1) p.2 (F.x - prodOp F.T G F.x))‖ := norm_add_le _ _
      _ ≤ c.CW * p.2 * (p.1 : ℝ) ^ 2 * v + c.CW * (cost G : ℝ) * v :=
          add_le_add (F.window_fejer p.1 hp.1 v hv p.2 hp.2) (h2.trans (ih hG'))
      _ = _ := by rw [cost_cons]; push_cast; ring

/-- `‖x_k‖² = ι` (from `I_k(ℝ) = ι`). -/
lemma norm_x_sq (hI : I univ = ENNReal.ofReal c.ι) : ‖F.x‖ ^ 2 = c.ι := by
  have h := F.I_eq univ MeasurableSet.univ
  rw [hI, F.P_univ] at h
  simp only [ContinuousLinearMap.one_apply] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) c.ι_pos.le).mp h.symm

/-- `‖x_k‖ = √ι`. -/
lemma norm_x (hI : I univ = ENNReal.ofReal c.ι) : ‖F.x‖ = Real.sqrt c.ι := by
  rw [← F.norm_x_sq hI, Real.sqrt_sq (norm_nonneg _)]

/-- `I_k([-v,v]) = ‖E_v x_k‖²`. -/
lemma I_Icc (v : ℝ) : (I (Icc (-v) v)).toReal = ‖F.E v F.x‖ ^ 2 := by
  rw [F.I_eq _ measurableSet_Icc, ENNReal.toReal_ofReal (by positivity)]; rfl

/-- Basic splitting: `‖E_v x‖ ≤ ‖G x‖ + C_W B(G) v` (introduction of sec:current). -/
lemma E_x_le (v : ℝ) (hv : 0 < v) (G : List (ℕ × ℕ)) (hG : c.LValid G) :
    ‖F.E v F.x‖ ≤ ‖prodOp F.T G F.x‖ + c.CW * (cost G : ℝ) * v := by
  have h1 : F.E v F.x = F.E v (prodOp F.T G F.x) + F.E v (F.x - prodOp F.T G F.x) := by
    rw [← map_add]; congr 1; abel
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (F.telescope v hv G hG))
  exact F.norm_P_apply_le _ measurableSet_Icc _

end LFibre

end Kpz.LaxChain
