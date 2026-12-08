import Kpz.Fibre.Dynamics
import Kpz.Singlet.InfiniteChain

/-!
# Bond commutators on the whole Hilbert space, and the closure of the Liouvillian

For a Hermitian nearest-neighbour bond `η` (`Kpz.Setting.Bond`) the commutator
`[h_{x,x+1}, ·]` is defined on local vectors in every frame containing the bond
(`Kpz.Setting.Bond.Kb`). It is bounded by `2M`, so it extends to a bounded operator on `ℋ`.
sec:hidden applies it to the non-local hidden density.

* `adB η x`: the bounded operator `[h_{x,x+1}, ·]` on `ℋ`, `‖adB η x v‖ ≤ 2M ‖v‖`;
  `adB_eq_Kb`: on `ℋ_{[b,b+L)}` with the bond inside the frame it is `Kb`;
  `adB_eq_zero`, `adB_mem`: it vanishes on vectors not meeting the bond and enlarges supports
  only by the bond; `adB_Sh`: translation covariance;
  `Kfun_eq_sum_adB`: on local vectors `K = Σ_x [h_{x,x+1}, ·]`.
* `GraphK η a w`: `(a, w)` lies in the closure of the graph of `K` on local vectors, i.e.
  `a ∈ D(K)` and `K a = w` for the closure `K` of lem:K(iii).
* `hasDerivAt_U_of_graphK`: then `t ↦ U_t a` is differentiable with derivative `U_t (i w)`
  (the closure is contained in the generator of `U`), and
  `U_sub_eq_integral`: `U_t a - a = ∫_0^t U_s (i w) ds`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Filter Topology Kpz.Setting Kpz.Rows
open scoped InnerProductSpace

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d] (η : Bond d)

/-! ### The commutator with one bond -/

lemma Kb_EL_frame (b : ℤ) (L : ℕ) (x : ℤ) (v : Hs d) :
    η.Kb b L x (EL (Iv b L) v) = η.Kb b L x v := by
  unfold Bond.Kb; rw [toMat_EL_of_subset le_rfl]

lemma Kb_sub (b : ℤ) (L : ℕ) (x : ℤ) (v v' : Hs d) :
    η.Kb b L x (v - v') = η.Kb b L x v - η.Kb b L x v' := by
  rw [sub_eq_add_neg, η.Kb_add, ← neg_one_smul ℂ v', η.Kb_smul, neg_one_smul, ← sub_eq_add_neg]

/-- `[h_{x,x+1}, E_{[-n,n]} v]`. -/
def adSeq (x : ℤ) (v : Hs d) (n : ℕ) : Hs d := η.Kb (-(n : ℤ)) (2 * n + 1) x v

lemma adSeq_frame {x : ℤ} {n : ℕ} (hn : x.natAbs < n) :
    -(n : ℤ) ≤ x ∧ x + 1 < -(n : ℤ) + ((2 * n + 1 : ℕ) : ℤ) := by
  constructor <;> push_cast <;> omega

lemma adSeq_sub (x : ℤ) (v : Hs d) {m n : ℕ} (hn : x.natAbs < n) (hmn : n ≤ m) :
    adSeq η x v m - adSeq η x v n =
      η.Kb (-(m : ℤ)) (2 * m + 1) x (EL (Iv (-(m : ℤ)) (2 * m + 1)) v -
        EL (Iv (-(n : ℤ)) (2 * n + 1)) v) := by
  unfold adSeq
  rw [Kb_sub, Kb_EL_frame]
  congr 1
  rw [← Kb_EL_frame η (-(n : ℤ)) (2 * n + 1) x v]
  exact (η.Kb_frame (EL_mem _ v) (by omega) (by push_cast; omega) (adSeq_frame hn)).symm

lemma norm_adSeq_le (x : ℤ) (v : Hs d) (n : ℕ) : ‖adSeq η x v n‖ ≤ 2 * η.M * ‖v‖ :=
  η.norm_Kb_le _ _ _ _

lemma cauchySeq_adSeq (x : ℤ) (v : Hs d) : CauchySeq (adSeq η x v) := by
  have hc := (tendsto_EL_box v).cauchySeq
  rw [Metric.cauchySeq_iff'] at hc ⊢
  intro ε hε
  have hM := η.M_pos
  obtain ⟨N, hN⟩ := hc (ε / (4 * η.M)) (by positivity)
  refine ⟨max N (x.natAbs + 1), fun n hn => ?_⟩
  have hN' : x.natAbs < max N (x.natAbs + 1) := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [dist_eq_norm, adSeq_sub η x v hN' hn]
  refine (η.norm_Kb_le _ _ _ _).trans_lt ?_
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 := hN (max N (x.natAbs + 1)) (le_max_left _ _)
  rw [dist_eq_norm] at h1 h2
  have h3 : ‖EL (Iv (-(n : ℤ)) (2 * n + 1)) v - EL (Iv (-((max N (x.natAbs + 1) : ℕ) : ℤ))
      (2 * max N (x.natAbs + 1) + 1)) v‖ < ε / (2 * η.M) := by
    have e : ε / (2 * η.M) = ε / (4 * η.M) + ε / (4 * η.M) := by field_simp; ring
    rw [e]
    refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (EL (Iv (-(N : ℤ)) (2 * N + 1)) v) _)
      (add_lt_add h1 ?_)
    rw [norm_sub_rev]; exact h2
  calc 2 * η.M * ‖_‖ < 2 * η.M * (ε / (2 * η.M)) := mul_lt_mul_of_pos_left h3 (by positivity)
    _ = ε := by field_simp

lemma adSeq_add (x : ℤ) (v w : Hs d) (n : ℕ) :
    adSeq η x (v + w) n = adSeq η x v n + adSeq η x w n := η.Kb_add _ _ _ _ _

lemma adSeq_smul (x : ℤ) (c : ℂ) (v : Hs d) (n : ℕ) :
    adSeq η x (c • v) n = c • adSeq η x v n := η.Kb_smul _ _ _ _ _

/-- The commutator `[h_{x,x+1}, v]` for every `v ∈ ℋ`: the limit of `[h_{x,x+1}, E_{[-n,n]} v]`. -/
def adBfun (x : ℤ) (v : Hs d) : Hs d := limUnder atTop (adSeq η x v)

lemma tendsto_adSeq (x : ℤ) (v : Hs d) :
    Tendsto (adSeq η x v) atTop (𝓝 (adBfun η x v)) :=
  (cauchySeq_adSeq η x v).tendsto_limUnder

/-- **The bond commutator** `[h_{x,x+1}, ·]` as a bounded operator on `ℋ`. -/
def adB (x : ℤ) : Hs d →L[ℂ] Hs d :=
  LinearMap.mkContinuous
    { toFun := adBfun η x
      map_add' := fun v w => by
        refine tendsto_nhds_unique (tendsto_adSeq η x (v + w)) ?_
        simp_rw [show adSeq η x (v + w) = fun n => adSeq η x v n + adSeq η x w n from
          funext (adSeq_add η x v w)]
        exact (tendsto_adSeq η x v).add (tendsto_adSeq η x w)
      map_smul' := fun c v => by
        refine tendsto_nhds_unique (tendsto_adSeq η x (c • v)) ?_
        simp_rw [show adSeq η x (c • v) = fun n => c • adSeq η x v n from
          funext (adSeq_smul η x c v)]
        exact (tendsto_adSeq η x v).const_smul c }
    (2 * η.M) (fun v => by
      show ‖adBfun η x v‖ ≤ 2 * η.M * ‖v‖
      exact le_of_tendsto (tendsto_adSeq η x v).norm
        (Eventually.of_forall fun n => norm_adSeq_le η x v n))

lemma adB_apply (x : ℤ) (v : Hs d) : adB η x v = adBfun η x v := rfl

lemma tendsto_adSeq' (x : ℤ) (v : Hs d) : Tendsto (adSeq η x v) atTop (𝓝 (adB η x v)) :=
  tendsto_adSeq η x v

lemma norm_adB_le (x : ℤ) (v : Hs d) : ‖adB η x v‖ ≤ 2 * η.M * ‖v‖ :=
  le_of_tendsto (tendsto_adSeq η x v).norm (Eventually.of_forall fun n => norm_adSeq_le η x v n)

lemma opNorm_adB_le (x : ℤ) : ‖adB η x‖ ≤ 2 * η.M :=
  ContinuousLinearMap.opNorm_le_bound _ (by linarith [η.M_pos]) (norm_adB_le η x)

/-- On `ℋ_{[b,b+L)}`, with the bond inside the frame, `adB` is the frame commutator. -/
theorem adB_eq_Kb {b : ℤ} {L : ℕ} {v : Hs d} (hv : v ∈ HL (Iv b L)) {x : ℤ}
    (hx : b ≤ x ∧ x + 1 < b + L) : adB η x v = η.Kb b L x v := by
  refine tendsto_nhds_unique (tendsto_adSeq η x v) (tendsto_const_nhds.congr' ?_)
  rw [EventuallyEq, eventually_atTop]
  refine ⟨b.natAbs + L, fun n hn => ?_⟩
  unfold adSeq
  exact (η.Kb_frame hv (by omega) (by push_cast; omega) hx).symm

/-- The commutator vanishes on vectors that do not meet the bond. -/
theorem adB_eq_zero {Λ : Set ℤ} {v : Hs d} (hv : v ∈ HL Λ) {x : ℤ} (h1 : x ∉ Λ)
    (h2 : x + 1 ∉ Λ) : adB η x v = 0 := by
  refine tendsto_nhds_unique (tendsto_adSeq η x v) (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun n => (η.Kb_eq_zero hv _ _ h1 h2).symm

/-- The commutator enlarges the support at most by the bond. -/
theorem adB_mem {Λ : Set ℤ} {v : Hs d} (hv : v ∈ HL Λ) (x : ℤ) :
    adB η x v ∈ HL (Λ ∪ {x, x + 1}) :=
  (isClosed_HL _).mem_of_tendsto (tendsto_adSeq η x v)
    (Eventually.of_forall fun n => η.Kb_mem hv _ _ _)

lemma Kb_Sh_local {b : ℤ} {L : ℕ} {v : Hs d} (hv : v ∈ HL (Iv b L)) {x : ℤ}
    (hx : b ≤ x ∧ x + 1 < b + L) (n : ℤ) :
    η.Kb (b + n) L (x + n) (Sh n v) = Sh n (η.Kb b L x v) := by
  unfold Bond.Kb
  rw [toMat_Sh, η.bondF_shift, Sh_emb]

lemma adB_Sh_local {b : ℤ} {L : ℕ} {v : Hs d} (hv : v ∈ HL (Iv b L)) (x n : ℤ) :
    adB η (x + n) (Sh n v) = Sh n (adB η x v) := by
  obtain ⟨b', L', hb', hL', hx'⟩ : ∃ (b' : ℤ) (L' : ℕ), b' ≤ b ∧ b + L ≤ b' + L' ∧
      (b' ≤ x ∧ x + 1 < b' + L') :=
    ⟨min b x, L + 2 + (b - x).natAbs + (x - b).natAbs, by omega, by omega, by omega, by omega⟩
  have hv' : v ∈ HL (Iv b' L') := HL_mono (Iv_subset hb' hL') hv
  rw [adB_eq_Kb η hv' hx', adB_eq_Kb η (Sh_mem_HL hv' n) (by omega), Kb_Sh_local η hv' hx']

/-- Translation covariance: `[h_{x+n,x+n+1}, 𝖲^n v] = 𝖲^n [h_{x,x+1}, v]`. -/
theorem adB_Sh (x n : ℤ) (v : Hs d) : adB η (x + n) (Sh n v) = Sh n (adB η x v) := by
  have h1 : Tendsto (fun N : ℕ => adB η (x + n) (Sh n (EL (Iv (-(N : ℤ)) (2 * N + 1)) v)))
      atTop (𝓝 (adB η (x + n) (Sh n v))) :=
    ((adB η (x + n)).continuous.comp (Sh (d := d) n).continuous).continuousAt.tendsto.comp
      (tendsto_EL_box v)
  have h2 : Tendsto (fun N : ℕ => Sh n (adB η x (EL (Iv (-(N : ℤ)) (2 * N + 1)) v)))
      atTop (𝓝 (Sh n (adB η x v))) :=
    ((Sh (d := d) n).continuous.comp (adB η x).continuous).continuousAt.tendsto.comp
      (tendsto_EL_box v)
  refine tendsto_nhds_unique h1 (h2.congr fun N => ?_)
  exact (adB_Sh_local η (EL_mem _ v) x n).symm

/-- On local vectors the Liouvillian is the sum of the bond commutators. -/
theorem Kfun_eq_sum_adB {a : ℤ} {r : ℕ} {v : Hs d} (hv : v ∈ HL (Iv a r)) :
    η.Kfun v = ∑ x ∈ Finset.Ico (a - 1) (a + r + 1), adB η x v := by
  rw [η.Kfun_eq hv (b := a - 1) (L := r + 2) le_rfl (by push_cast; omega), η.KΛ_apply,
    show a - 1 + ((r + 2 : ℕ) : ℤ) = a + r + 1 by push_cast; ring]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_Ico] at hx
  by_cases hxr : x + 1 < a + r + 1
  · exact (adB_eq_Kb η (HL_mono (Iv_subset (by omega) (by push_cast; omega)) hv)
      (by push_cast; omega)).symm
  · rw [η.Kb_eq_zero_of_not_frame (by push_cast; omega), adB_eq_zero η hv (x := x)
      (by simp only [Iv, Set.mem_ofPred_eq]; omega) (by simp only [Iv, Set.mem_ofPred_eq]; omega)]

/-! ### The closure of the Liouvillian -/

/-- `(a, w)` is in the closure of the graph of the Liouvillian on local vectors: `a ∈ D(K)` and
`K a = w` for the closure `K` (lem:K(iii)). -/
def GraphK (a w : Hs d) : Prop :=
  ∃ v : ℕ → Hs d, (∀ n, v n ∈ Loc d) ∧ Tendsto v atTop (𝓝 a) ∧
    Tendsto (fun n => η.Kfun (v n)) atTop (𝓝 w)

lemma graphK_local {v : Hs d} (hv : v ∈ Loc d) : GraphK η v (η.Kfun v) :=
  ⟨fun _ => v, fun _ => hv, tendsto_const_nhds, tendsto_const_nhds⟩

lemma U_sub_eq_integral_local (v : Hs d) (hv : v ∈ Loc d) (t : ℝ) :
    η.U t v - v = ∫ s in (0 : ℝ)..t, η.U s (Complex.I • η.Kfun v) := by
  have hd := fun s => η.hasDerivAt_U ⟨v, hv⟩ s
  have hc : Continuous fun s => η.U s (Complex.I • η.Kfun v) := η.continuous_U _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _), η.U_zero]

/-- On the closure of `K`: `U_t a - a = ∫_0^t U_s (i K a) ds`. -/
theorem U_sub_eq_integral {a w : Hs d} (h : GraphK η a w) (t : ℝ) :
    η.U t a - a = ∫ s in (0 : ℝ)..t, η.U s (Complex.I • w) := by
  obtain ⟨v, hv, h1, h2⟩ := h
  have hL : Tendsto (fun n => η.U t (v n) - v n) atTop (𝓝 (η.U t a - a)) :=
    (((η.U t).continuous.tendsto a).comp h1).sub h1
  refine tendsto_nhds_unique hL ?_
  simp_rw [fun n => U_sub_eq_integral_local η (v n) (hv n) t]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ n, ‖(∫ s in (0 : ℝ)..t, η.U s (Complex.I • η.Kfun (v n))) -
      ∫ s in (0 : ℝ)..t, η.U s (Complex.I • w)‖ ≤ ‖η.Kfun (v n) - w‖ * |t - 0| := by
    intro n
    rw [← intervalIntegral.integral_sub ((η.continuous_U _).intervalIntegrable _ _)
      ((η.continuous_U _).intervalIntegrable _ _)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
    rw [← map_sub, η.norm_U, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  refine squeeze_zero (fun n => norm_nonneg _) hb ?_
  have := ((tendsto_iff_norm_sub_tendsto_zero.1 h2).mul_const |t - 0|)
  simpa using this

/-- **The closure of `K` is contained in the generator of `U`**: on `(a, w) ∈ graph(K)`,
`d/dt U_t a = U_t (i w)`. -/
theorem hasDerivAt_U_of_graphK {a w : Hs d} (h : GraphK η a w) (t : ℝ) :
    HasDerivAt (fun t => η.U t a) (η.U t (Complex.I • w)) t := by
  have e : (fun t => η.U t a) = fun t => a + ∫ s in (0 : ℝ)..t, η.U s (Complex.I • w) := by
    funext t; rw [← U_sub_eq_integral η h t]; abel
  rw [e]
  have hc : Continuous fun s => η.U s (Complex.I • w) := η.continuous_U _
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add a

end Kpz.Singlet
