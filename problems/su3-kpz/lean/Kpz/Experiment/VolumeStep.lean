import Kpz.Experiment.WallLocality
import Kpz.Experiment.FiniteChain
import Kpz.Setting.Swap

/-!
# Volume dependence of the finite-chain dynamics, with a rate

The manuscript controls the difference between the dynamics on `Λ_N = [-N+1, N]` and on the infinite
chain by the operator-norm Lieb–Robinson bound eq:LR-local (used in the proofs of thm:wall
and of lem:twomeas-limit).  Here the corresponding bound is proved in the
Hilbert–Schmidt norm of `ℋ`, with explicit constants, from the quasi-locality `Kpz.Setting.tailΛ`:

* `volume_step`: for `O` supported on `{0, 1}`,
  `‖τ^{Λ_k}_s(O) - τ^{Λ_{k+1}}_s(O)‖ ≤ ‖O‖ (8s)^k/k! e^{8s}`;
* `finiteBondTransfer_step`, `finiteBondTransfer_rate`: the integrated currents
  `A_N = ∫_0^t τ^{Λ_N}_u(j_0) du` satisfy `‖A_N - A‖ ≤ 2 t ‖j_0‖ e^{32t - N}`, `A = ∫_0^t τ_u(j_0) du`.
-/
noncomputable section
open Filter Set Finset Matrix MeasureTheory
open scoped Topology InnerProductSpace
namespace Kpz.Experiment

open Kpz.Rows Kpz.Setting Kpz.Transport
open Kpz.Lax
variable {d : ℕ} [NeZero d]

/-- The bond commutator is controlled by the parts of `v` that meet the two sites of the bond. -/
lemma norm_Kb_le_tail (b : ℤ) (L : ℕ) (X : ℤ) (v : Hs d) :
    ‖(swapBond d).Kb b L X v‖ ≤ 2 * (‖v - EL (Ns X) v‖ + ‖v - EL (Ns (X + 1)) v‖) := by
  set w := EL (Ns X ∩ Ns (X + 1)) v with hw
  have hwm : w ∈ HL (Ns X ∩ Ns (X + 1)) := EL_mem _ _
  have k1 : (swapBond d).Kb b L X w = 0 := (swapBond d).Kb_eq_zero hwm b L (fun h => h.1 rfl) (fun h => h.2 rfl)
  have e1 : (swapBond d).Kb b L X v = (swapBond d).Kb b L X (v - w) := by
    have := (swapBond d).Kb_add b L X (v - w) w
    rw [sub_add_cancel, k1, add_zero] at this
    exact this
  rw [e1]
  have n1 := norm_Kb_le b L X (v - w)
  have n5 : ‖v - w‖ ≤ ‖v - EL (Ns X) v‖ + ‖v - EL (Ns (X + 1)) v‖ := norm_sub_EL_inter _ _ v
  linarith

/-- The finite-volume dynamics preserves the operators of the volume. -/
lemma UΛ_mem {b : ℤ} {L : ℕ} {v : Hs d} (hv : v ∈ HL (Iv b L)) (t : ℝ) :
    UΛ b L t v ∈ HL (Iv b L) := by
  rw [← emb_eq_of_mem hv, UΛ_emb_heisenberg]
  exact emb_mem b _

/-- On operators of the smaller volume, the Liouvillians of `[1-k, k]` and `[-k, k+1]` differ by
the commutators with the two boundary bonds. -/
lemma KΛ_step {k : ℕ} (hk : 1 ≤ k) {v : Hs d} (hv : v ∈ HL (Iv (1 - (k : ℤ)) (2 * k))) :
    KΛ (-(k : ℤ)) (2 * k + 2) v - KΛ (1 - (k : ℤ)) (2 * k) v =
      (swapBond d).Kb (-(k : ℤ)) (2 * k + 2) (-(k : ℤ)) v + (swapBond d).Kb (-(k : ℤ)) (2 * k + 2) (k : ℤ) v := by
  rw [(swapBond d).KΛ_apply, (swapBond d).KΛ_apply]
  have hsub : Finset.Ico (1 - (k : ℤ)) (1 - (k : ℤ) + ((2 * k : ℕ) : ℤ)) ⊆
      Finset.Ico (-(k : ℤ)) (-(k : ℤ) + ((2 * k + 2 : ℕ) : ℤ)) := by
    intro X hX
    rw [Finset.mem_Ico] at hX ⊢
    push_cast at hX ⊢
    omega
  rw [Finset.sum_subset hsub (fun X _ hX => (swapBond d).Kb_eq_zero_of_not_frame (by
      rw [Finset.mem_Ico] at hX
      push_cast at hX ⊢
      omega) v), ← Finset.sum_sub_distrib]
  have hterm : ∀ X ∈ Finset.Ico (-(k : ℤ)) (-(k : ℤ) + ((2 * k + 2 : ℕ) : ℤ)),
      (swapBond d).Kb (-(k : ℤ)) (2 * k + 2) X v - (swapBond d).Kb (1 - (k : ℤ)) (2 * k) X v =
        (if X = -(k : ℤ) then (swapBond d).Kb (-(k : ℤ)) (2 * k + 2) (-(k : ℤ)) v else 0) +
          (if X = (k : ℤ) then (swapBond d).Kb (-(k : ℤ)) (2 * k + 2) (k : ℤ) v else 0) := by
    intro X hX
    rw [Finset.mem_Ico] at hX
    push_cast at hX
    by_cases h1 : X = -(k : ℤ)
    · subst h1
      rw [if_pos rfl, if_neg (by omega), add_zero,
        (swapBond d).Kb_eq_zero_of_not_frame (b := 1 - (k : ℤ)) (by omega) v, sub_zero]
    · rw [if_neg h1, zero_add]
      by_cases h2 : X = (k : ℤ)
      · subst h2
        rw [if_pos rfl, (swapBond d).Kb_eq_zero_of_not_frame (b := 1 - (k : ℤ)) (by push_cast; omega) v, sub_zero]
      · rw [if_neg h2]
        by_cases h3 : X = (k : ℤ) + 1
        · rw [(swapBond d).Kb_eq_zero_of_not_frame (by push_cast; omega) v,
            (swapBond d).Kb_eq_zero_of_not_frame (by push_cast; omega) v, sub_zero]
        · rw [(swapBond d).Kb_frame hv (by omega) (by push_cast; omega) (by push_cast; omega), sub_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (by rw [Finset.mem_Ico]; push_cast; omega),
    if_pos (by rw [Finset.mem_Ico]; push_cast; omega)]

/-- **Volume step.**  For `O` supported on `{0, 1}`, `k ≥ 1` and `s ≥ 0`, the evolutions of `O` on
`[1-k, k]` and on `[-k, k+1]` differ in `ℋ` by at most `‖O‖ (8s)^k/k! e^{8s}`. -/
theorem volume_step {O : Hs d} (hO : O ∈ HL (Iv 0 2)) {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    ‖UΛ (1 - (k : ℤ)) (2 * k) s O - UΛ (-(k : ℤ)) (2 * k + 2) s O‖ ≤
      ‖O‖ * (8 * s) ^ k / k.factorial * Real.exp (8 * s) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  set ba : ℤ := 1 - ((n + 1 : ℕ) : ℤ) with hba
  set bb : ℤ := -((n + 1 : ℕ) : ℤ) with hbb
  set ψa : ℝ → Hs d := fun s => UΛ ba (2 * (n + 1)) ((1 : ℝ) * s) O with hψa
  set ψb : ℝ → Hs d := fun s => UΛ bb (2 * (n + 1) + 2) ((1 : ℝ) * s) O with hψb
  have hOL : O ∈ Loc d := mem_Loc_of_mem hO
  have hda : ∀ s, HasDerivAt ψa ((((1 : ℝ) : ℂ) * Complex.I) • KΛ ba (2 * (n + 1)) (ψa s)) s :=
    fun s => (swapBond d).hasDerivAt_UΛ ba _ hOL 1 s
  have hdb : ∀ s, HasDerivAt ψb ((((1 : ℝ) : ℂ) * Complex.I) • KΛ bb (2 * (n + 1) + 2) (ψb s)) s :=
    fun s => (swapBond d).hasDerivAt_UΛ bb _ hOL 1 s
  set c : ℂ := ((1 : ℝ) : ℂ) * Complex.I with hc
  have hcre : c.re = 0 := by simp [hc]
  have hcn : ‖c‖ = 1 := by simp [hc]
  set g : ℝ → ℝ := fun s => ‖ψa s - ψb s‖ ^ 2 with hg
  have hgd : ∀ u, HasDerivAt g (2 * (⟪ψa u - ψb u,
      c • KΛ ba (2 * (n + 1)) (ψa u) - c • KΛ bb (2 * (n + 1) + 2) (ψb u)⟫_ℂ).re) u :=
    fun u => hasDerivAt_norm_sq_complex ((hda u).sub (hdb u))
  have hdiff : Differentiable ℝ g := fun u => (hgd u).differentiableAt
  have hsq : ∀ u, √(g u) = ‖ψa u - ψb u‖ := fun u => Real.sqrt_sq (norm_nonneg _)
  have hg0 : g 0 = 0 := by
    simp only [hg, hψa, hψb, mul_zero, (swapBond d).UΛ_zero, sub_self, norm_zero]
    norm_num
  have hOa : O ∈ HL (Iv ba (2 * (n + 1))) :=
    HL_mono (Iv_subset (by rw [hba]; push_cast; omega) (by rw [hba]; push_cast; omega)) hO
  have hb : ∀ u, 0 ≤ u → deriv g u ≤ 2 * √(g u) *
      (8 * √(g u) + 8 * (‖O‖ * (8 * u) ^ n / n.factorial * Real.exp (8 * u))) := by
    intro u hu
    rw [(hgd u).deriv, hsq]
    set x := ψa u - ψb u with hx
    have hmem : ψa u ∈ HL (Iv ba (2 * (n + 1))) := UΛ_mem hOa _
    set D := (swapBond d).Kb bb (2 * (n + 1) + 2) bb (ψa u) + (swapBond d).Kb bb (2 * (n + 1) + 2) ((n + 1 : ℕ) : ℤ) (ψa u)
      with hD
    have hstep : KΛ bb (2 * (n + 1) + 2) (ψa u) - KΛ ba (2 * (n + 1)) (ψa u) = D :=
      KΛ_step (by omega) hmem
    have e : c • KΛ ba (2 * (n + 1)) (ψa u) - c • KΛ bb (2 * (n + 1) + 2) (ψb u) =
        c • KΛ bb (2 * (n + 1) + 2) x - c • D := by
      rw [← hstep, hx, map_sub]
      simp only [smul_sub]
      abel
    have hr : (⟪x, KΛ bb (2 * (n + 1) + 2) x⟫_ℂ).im = 0 := by
      apply Complex.conj_eq_iff_im.mp
      rw [inner_conj_symm, (swapBond d).KΛ_symm]
    have hin : (⟪x, c • KΛ bb (2 * (n + 1) + 2) x - c • D⟫_ℂ).re = -(c * ⟪x, D⟫_ℂ).re := by
      rw [inner_sub_right, inner_smul_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
        hcre, hr]
      ring
    have h3 : -(c * ⟪x, D⟫_ℂ).re ≤ ‖x‖ * ‖D‖ := by
      have a1 : -(c * ⟪x, D⟫_ℂ).re ≤ ‖c * ⟪x, D⟫_ℂ‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      rw [norm_mul, hcn, one_mul] at a1
      exact a1.trans (norm_inner_le_norm _ _)
    have htail : ∀ y : ℤ, (y ≤ -(n : ℤ) ∨ 1 + (n : ℤ) ≤ y) →
        ‖ψa u - EL (Ns y) (ψa u)‖ ≤ ‖O‖ * (8 * u) ^ n / n.factorial * Real.exp (8 * u) := by
      intro y hy
      have := tailΛ ba (2 * (n + 1)) hO n y (by
        rcases hy with h | h
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))) u
      rw [abs_of_nonneg hu] at this
      simpa only [hψa, one_mul] using this
    have hDn : ‖D‖ ≤ 8 * (‖O‖ * (8 * u) ^ n / n.factorial * Real.exp (8 * u)) := by
      have t1 := htail bb (Or.inl (by rw [hbb]; push_cast; omega))
      have t2 := htail (bb + 1) (Or.inl (by rw [hbb]; push_cast; omega))
      have t3 := htail ((n + 1 : ℕ) : ℤ) (Or.inr (by push_cast; omega))
      have t4 := htail (((n + 1 : ℕ) : ℤ) + 1) (Or.inr (by push_cast; omega))
      have k1 := norm_Kb_le_tail bb (2 * (n + 1) + 2) bb (ψa u)
      have k2 := norm_Kb_le_tail bb (2 * (n + 1) + 2) ((n + 1 : ℕ) : ℤ) (ψa u)
      calc ‖D‖ ≤ ‖(swapBond d).Kb bb (2 * (n + 1) + 2) bb (ψa u)‖ +
            ‖(swapBond d).Kb bb (2 * (n + 1) + 2) ((n + 1 : ℕ) : ℤ) (ψa u)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    rw [e, hin]
    have hx0 := norm_nonneg x
    have hB0 : 0 ≤ ‖O‖ * (8 * u) ^ n / n.factorial * Real.exp (8 * u) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hDn hx0, mul_nonneg hx0 hx0]
  have key := gronwall_step (g := g) (M := ‖O‖) (n := n) (norm_nonneg O) hg0
    (fun s => sq_nonneg _) hdiff hb s hs
  rw [hsq] at key
  simpa only [hψa, hψb, one_mul] using key

lemma integral_volume_step {O : Hs d} (hO : O ∈ HL (Iv 0 2)) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖(∫ u in (0 : ℝ)..t, UΛ (1 - (k : ℤ)) (2 * k) u O) -
        ∫ u in (0 : ℝ)..t, UΛ (-(k : ℤ)) (2 * k + 2) u O‖ ≤
      t * (‖O‖ * (8 * t) ^ k / k.factorial * Real.exp (8 * t)) := by
  have ca : Continuous fun u => UΛ (1 - (k : ℤ)) (2 * k) u O :=
    ((swapBond d).analytic_KΛloc _ _).continuous_U _
  have cb : Continuous fun u => UΛ (-(k : ℤ)) (2 * k + 2) u O :=
    ((swapBond d).analytic_KΛloc _ _).continuous_U _
  rw [← intervalIntegral.integral_sub (ca.intervalIntegrable _ _) (cb.intervalIntegrable _ _)]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) t,
      ‖UΛ (1 - (k : ℤ)) (2 * k) u O - UΛ (-(k : ℤ)) (2 * k + 2) u O‖ ≤
        ‖O‖ * (8 * t) ^ k / k.factorial * Real.exp (8 * t) := by
    intro u hu
    rw [Set.uIoc_of_le ht] at hu
    refine (volume_step hO hk hu.1.le).trans ?_
    have h1 : (8 * u) ^ k ≤ (8 * t) ^ k :=
      pow_le_pow_left₀ (by linarith [hu.1]) (by linarith [hu.2]) k
    have h2 : Real.exp (8 * u) ≤ Real.exp (8 * t) := Real.exp_le_exp.2 (by linarith [hu.2])
    have h3 : (0 : ℝ) < k.factorial := by positivity
    have h4 : ‖O‖ * (8 * u) ^ k / k.factorial ≤ ‖O‖ * (8 * t) ^ k / k.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h3.le
    exact mul_le_mul h4 h2 (Real.exp_pos _).le
      (div_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) h3.le)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_nonneg ht, mul_comm]

lemma succ_frame (k : ℕ) : (1 - ((k + 1 : ℕ) : ℤ)) = -(k : ℤ) := by push_cast; ring

/-- The integrated currents on `[1-k, k]` and `[-k, k+1]`. -/
theorem finiteBondTransfer_step (q : Matrix (Fin d) (Fin d) ℂ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖finiteBondTransfer q (1 - (k : ℤ)) (2 * k) t -
        finiteBondTransfer q (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) t‖ ≤
      t * (‖jv q 0‖ * (8 * t) ^ k / k.factorial * Real.exp (8 * t)) := by
  rw [finiteBondTransfer_eq, finiteBondTransfer_eq, succ_frame, Nat.mul_succ]
  exact integral_volume_step (jv_mem 0) hk ht

/-- The exponential form of the step. -/
theorem finiteBondTransfer_step_exp (q : Matrix (Fin d) (Fin d) ℂ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖finiteBondTransfer q (1 - (k : ℤ)) (2 * k) t -
        finiteBondTransfer q (1 - ((k + 1 : ℕ) : ℤ)) (2 * (k + 1)) t‖ ≤
      t * ‖jv q 0‖ * Real.exp (32 * t) * Real.exp (-1) ^ k := by
  refine (finiteBondTransfer_step q hk ht).trans ?_
  have h2 := decay_le (x := 8 * t) (by positivity) k
  have e : ‖jv q 0‖ * (8 * t) ^ k / k.factorial * Real.exp (8 * t) =
      ‖jv q 0‖ * ((8 * t) ^ k / k.factorial * Real.exp (8 * t)) := by ring
  rw [e]
  calc t * (‖jv q 0‖ * ((8 * t) ^ k / k.factorial * Real.exp (8 * t)))
      ≤ t * (‖jv q 0‖ * Real.exp (4 * (8 * t) - k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) ht
    _ = t * ‖jv q 0‖ * Real.exp (32 * t) * Real.exp (-1) ^ k := by
        rw [← Real.exp_nat_mul, mul_assoc (t * ‖jv q 0‖), ← Real.exp_add,
          show 4 * (8 * t) - (k : ℝ) = 32 * t + (k : ℝ) * -1 by ring]
        ring

/-- A sequence with geometrically small steps is geometrically close to its limit. -/
lemma dist_limit_of_geometric_steps {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {a : E}
    (hx : Tendsto x atTop (𝓝 a)) {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr1 : r < 1) {N₀ : ℕ}
    (hstep : ∀ k, N₀ ≤ k → ‖x k - x (k + 1)‖ ≤ c * r ^ k) {N : ℕ} (hN : N₀ ≤ N) :
    ‖x N - a‖ ≤ c * r ^ N / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hm : ∀ m : ℕ, ‖x N - x (N + m)‖ ≤ c * r ^ N * ∑ i ∈ Finset.range m, r ^ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hstep (N + m) (by omega)
      calc ‖x N - x (N + (m + 1))‖ ≤ ‖x N - x (N + m)‖ + ‖x (N + m) - x (N + m + 1)‖ := by
            rw [← add_assoc]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ c * r ^ N * ∑ i ∈ Finset.range m, r ^ i + c * r ^ (N + m) := add_le_add ih h
        _ = c * r ^ N * ∑ i ∈ Finset.range (m + 1), r ^ i := by
            rw [Finset.sum_range_succ, pow_add]; ring
  have hgeo : ∀ m : ℕ, ∑ i ∈ Finset.range m, r ^ i ≤ (1 - r)⁻¹ := fun m =>
    sum_le_hasSum _ (fun i _ => pow_nonneg hr0 i) (hasSum_geometric_of_lt_one hr0 hr1)
  have hlim : Tendsto (fun m => ‖x N - x (N + m)‖) atTop (𝓝 ‖x N - a‖) :=
    (tendsto_const_nhds.sub (hx.comp (tendsto_add_atTop_nat N |>.congr fun m => by
      rw [add_comm]))).norm
  refine le_of_tendsto hlim (Eventually.of_forall fun m => (hm m).trans ?_)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hgeo m) (mul_nonneg hc (pow_nonneg hr0 N))

/-- **Rate of the thermodynamic limit of the integrated current**:
`‖A_N - A‖ ≤ 2 t ‖j_0‖ e^{32t - N}` for `N ≥ 1`, `t ≥ 0`. -/
theorem finiteBondTransfer_rate (q : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖finiteBondTransfer q (1 - (N : ℤ)) (2 * N) t - Nt q t‖ ≤
      2 * (t * ‖jv q 0‖ * Real.exp (32 * t) * Real.exp (-1) ^ N) := by
  have hr2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hr1 : Real.exp (-1) < 1 := by linarith
  have h := dist_limit_of_geometric_steps (x := fun n : ℕ => finiteBondTransfer q (1 - (n : ℤ)) (2 * n) t)
    (by simpa only [finiteBondTransfer_eq] using tendsto_integrated_bond_current q t)
    (c := t * ‖jv q 0‖ * Real.exp (32 * t))
    (by positivity) (Real.exp_pos _).le hr1 (N₀ := 1)
    (fun k hk => finiteBondTransfer_step_exp q hk ht) hN
  refine h.trans ?_
  have hpos : 0 ≤ t * ‖jv q 0‖ * Real.exp (32 * t) * Real.exp (-1) ^ N := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Kpz.Experiment
