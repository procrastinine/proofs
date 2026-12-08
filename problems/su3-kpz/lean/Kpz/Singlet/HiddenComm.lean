import Kpz.Singlet.HiddenDensity

/-!
# The hidden density commutes with the bonds away from it (lem:hidden (iii), (iv))

* `adB_dvec_eq_zero`, `norm_adB_dvec_sq_le`: the bond commutator of a diagonal vector vanishes,
  or is small, if the function is invariant, or invariant outside an event of small probability,
  under the moves `ω_x = ω_{x+1} = c ↦ ω_x = ω_{x+1} = b` of `e_x`.
* `adB_sigmaR_interior`: inside its window the approximant `σ^{(r)}_m` commutes with the bonds
  (two equal letters cancel in the reduced word); `norm_adB_sigmaR_left_sq_le`: the bond just
  left of the window; `sigLoc_pair`, `norm_adB_sigmaR_pair_sq_le`: `e_{m-1}` and
  `σ^{(r)}_{m-1} + σ^{(r)}_m`.
* lem:hidden(iii): `adB_sigma_eq_zero` (`[e_l, σ_m] = 0` for `m ∉ {l, l+1}`) and
  `adB_sigma_pair` (`[e_l, σ_l + σ_{l+1}] = 0`).
* lem:hidden(iv): `jHid l = i[e_l, σ_{l+1}]`, the hidden current, and `graphK_aHid`:
  `a ∈ D(K)` with `K a = i(j^σ_0 - j^σ_{-1})` (`GraphK`: the pair is in the closure of the graph
  of the Liouvillian on local vectors).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Matrix Filter Topology Kpz.Setting Kpz.Rows Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

/-! ### Limits -/

lemma tendsto_zero_of_sq_le {f : ℕ → Hs d} {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ r, ‖f r‖ ^ 2 ≤ c r) : Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun r => Real.le_sqrt_of_sq_le (h r)) ?_
  simpa using hc.sqrt

lemma tendsto_geom (C : ℝ) (k : ℕ) :
    Tendsto (fun r : ℕ => C * (17 / 18 : ℝ) ^ (r + k)) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 17 / 18)
    (by norm_num)).comp (tendsto_add_atTop_nat k)
  simpa using this.const_mul C

/-! ### Bond commutators of diagonal vectors -/

lemma ex_setPair {a : ℤ} {L : ℕ} (u : Config d L) (p q : Fin L) (b : Fin d) :
    ex a L (setPair u p q b) =
      Function.update (Function.update (ex a L u) (a + p) b) (a + q) b := by
  unfold setPair; rw [ex_update, ex_update]

/-- The bond commutator of a diagonal vector vanishes if the function is invariant under the
moves of the bond. -/
theorem adB_dvec_eq_zero (f : ICfg d → ℝ) {a x : ℤ} {L : ℕ} (hx : a ≤ x ∧ x + 1 < a + L)
    (hinv : ∀ ω : ICfg d, ω x = ω (x + 1) → ∀ b,
      f (Function.update (Function.update ω x b) (x + 1) b) = f ω) :
    adB (tlB d) x (dvec f a L) = 0 := by
  rw [adB_dvec f hx, comm_tl_diag_eq_zero, Kpz.Rows.emb_zero]
  intro w w' h
  rw [tl_apply] at h
  split_ifs at h with hc
  · obtain ⟨h1, h2, h3⟩ := hc
    set i : Fin L := ⟨(x - a).toNat, by omega⟩ with hi
    set j : Fin L := ⟨(x - a).toNat + 1, by omega⟩ with hj
    have hij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [hi, hj] at this
    have hai : a + (i : ℕ) = x := by simp [hi]; omega
    have haj : a + (j : ℕ) = x + 1 := by simp [hj]; omega
    have hw' : w' = setPair w i j (w' i) := funext fun k => by
      by_cases hk : k = i
      · rw [hk, setPair_left hij]
      by_cases hk' : k = j
      · rw [hk', setPair_right, h2]
      rw [setPair_of_ne hk hk', h3 k hk hk']
    have e1 : ex a L w x = w i := by rw [← hai, ex_apply]
    have e2 : ex a L w (x + 1) = w j := by rw [← haj, ex_apply]
    rw [hw', ex_setPair, hai, haj, hinv]
    rw [e1, e2]; exact h1
  · exact absurd rfl h

/-- The bond commutator of a diagonal vector is small if the function is bounded and invariant
under the moves of the bond outside an event of small probability. -/
theorem norm_adB_dvec_sq_le (f : ICfg d → ℝ) {a x : ℤ} {L : ℕ} (hx : a ≤ x ∧ x + 1 < a + L)
    (B : ℝ) (hf : ∀ ω, |f ω| ≤ B) (G : ICfg d → Prop) [DecidablePred G]
    (hinv : ∀ ω : ICfg d, G ω → ω x = ω (x + 1) → ∀ b,
      f (Function.update (Function.update ω x b) (x + 1) b) = f ω) :
    ‖adB (tlB d) x (dvec f a L)‖ ^ 2 ≤
      4 * B ^ 2 * d * avg (fun u : Config d L => if G (ex a L u) then (0 : ℝ) else 1) := by
  rw [adB_dvec f hx]
  set i : Fin L := ⟨(x - a).toNat, by omega⟩ with hi
  set j : Fin L := ⟨(x - a).toNat + 1, by omega⟩ with hj
  have hij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [hi, hj] at this
  have hai : a + (i : ℕ) = x := by simp [hi]; omega
  have haj : a + (j : ℕ) = x + 1 := by simp [hj]; omega
  refine norm_emb_comm_sq_le hij (fun u => f (ex a L u)) B (fun u => hf _)
    (fun u => G (ex a L u)) fun w hG hw b => ?_
  have e1 : ex a L w x = w i := by rw [← hai, ex_apply]
  have e2 : ex a L w (x + 1) = w j := by rw [← haj, ex_apply]
  rw [ex_setPair, hai, haj]
  refine hinv _ hG ?_ b
  rw [e1, e2]; exact hw

/-! ### The approximants and the bonds -/

/-- Inside its window the approximant commutes with the bonds: two equal letters cancel in the
reduced word. -/
theorem adB_sigmaR_interior {r : ℕ} {m x : ℤ} (h1 : m - r ≤ x) (h2 : x + 2 ≤ m) :
    adB (tlB d) x (sigmaR r m) = 0 := by
  unfold sigmaR
  rw [adB_dvec _ ⟨h1, by push_cast; omega⟩, comm_tl_diag_eq_zero, Kpz.Rows.emb_zero]
  intro w w' hww'
  rw [tl_apply] at hww'
  split_ifs at hww' with hc
  · obtain ⟨hw1, hw2, hw3⟩ := hc
    have hp : (x - (m - r)).toNat + 1 < r + 1 := by omega
    rw [sigLoc_ex (by omega), sigLoc_ex (by omega), ← stk_eq_of_tl hp hw1 hw2 hw3 (by omega),
      ← hw3 ⟨r, by omega⟩ (by simp; omega) (by simp; omega)]
  · exact absurd rfl hww'

/-- The bond just left of the window of `σ^{(r+1)}_m`. -/
theorem norm_adB_sigmaR_left_sq_le (hd : 3 ≤ d) (r : ℕ) (m : ℤ) :
    ‖adB (tlB d) (m - r - 2) (sigmaR (r + 1) m)‖ ^ 2 ≤
      4 * d * ((3 / 2) ^ 3 * (17 / 18) ^ (r + 2)) := by
  have ha : m - (r : ℤ) - 2 = m - ((r + 2 : ℕ) : ℤ) := by push_cast; ring
  have e1 : sigmaR (d := d) (r + 1) m = dvec (sigLoc (r + 1) m) (m - (r + 2 : ℕ)) (r + 2 + 1) :=
    dvec_frame (sigLoc_depOn (r + 1) m) (by push_cast; omega) (by push_cast; omega)
  rw [e1, ha]
  refine (norm_adB_dvec_sq_le _ ⟨le_rfl, by push_cast; omega⟩ 1
    (fun ω => (abs_sigLoc _ _ ω).le) (fun ω => 2 ≤ (red (pastW r m ω)).length) ?_).trans ?_
  · intro ω hG hω b
    have hp : pastW r m (Function.update (Function.update ω (m - (r + 2 : ℕ)) b)
        (m - (r + 2 : ℕ) + 1) b) = pastW r m ω :=
      pastW_congr fun y h1 h2 => by
        rw [Function.update_of_ne (by push_cast at h1 ⊢; omega),
          Function.update_of_ne (by push_cast at h1 ⊢; omega)]
    rw [sigLoc_succ_of_two_le hG, sigLoc_succ_of_two_le (by rwa [hp])]
    refine sigLoc_depOn r m _ _ fun i => ?_
    rw [Function.update_of_ne (by push_cast; omega), Function.update_of_ne (by push_cast; omega)]
  · rw [show (4 : ℝ) * 1 ^ 2 * d = 4 * d by ring]
    gcongr
    calc avg (fun u : Config d (r + 2 + 1) =>
          if 2 ≤ (red (pastW r m (ex (m - (r + 2 : ℕ)) (r + 2 + 1) u))).length then (0 : ℝ) else 1)
        ≤ avg (fun u : Config d (r + 2 + 1) => if dep u (r + 2) ≤ 3 then (1 : ℝ) else 0) := by
          refine avg_mono fun u => ?_
          by_cases h1 : 2 ≤ (red (pastW r m (ex (m - (r + 2 : ℕ)) (r + 2 + 1) u))).length
          · rw [if_pos h1]; split_ifs <;> norm_num
          · rw [if_neg h1, if_pos]
            have e2 := length_red_pastW_succ_le (r + 1) m (ex (m - (r + 2 : ℕ)) (r + 2 + 1) u)
            have e3 := length_red_pastW_succ_le r m (ex (m - (r + 2 : ℕ)) (r + 2 + 1) u)
            have e4 : stk u (r + 1 + 1) = stk u (r + 2) := rfl
            rw [red_pastW_ex (by omega) u, e4] at e2
            unfold dep; omega
      _ ≤ _ := avg_dep_le_le hd (by omega) 3

/-- lem:hidden(iii) for the approximants: if `ω_{m-1} = ω_m`, the steps `m-1` and `m` cancel,
provided the reduced word of the past has length at least two. -/
lemma sigLoc_pair {r : ℕ} {m : ℤ} {ω : ICfg d} (h : 2 ≤ (red (pastW r (m - 1) ω)).length)
    (hω : ω (m - 1) = ω m) : sigLoc (r + 1) (m - 1) ω + sigLoc (r + 1) m ω = 0 := by
  have h1 : sigLoc (r + 1) (m - 1) ω =
      if ω (m - 1) = tgt (red (pastW r (m - 1) ω)) then -1 else 1 := by
    unfold sigLoc; rw [pastW_succ_cons, tgt_red_cons _ h]
  have h2 : sigLoc (r + 1) m ω =
      if ω m = tgt (push (red (pastW r (m - 1) ω)) (ω (m - 1))) then -1 else 1 := by
    unfold sigLoc; rw [pastW_succ_concat, red_concat]
  rw [h1, h2, ← hω]
  have hne : red (pastW r (m - 1) ω) ≠ [] := by
    intro h'; rw [h'] at h; simp at h
  by_cases hb : ω (m - 1) = tgt (red (pastW r (m - 1) ω))
  · rw [if_pos hb, if_neg]
    · norm_num
    · rw [hb]; exact fun e => tgt_push_tgt (reduced_red _) h e.symm
  · rw [if_neg hb, if_pos (tgt_push_of_ne hb hne).symm]; norm_num

/-- `e_{m-1}` and `σ^{(r+1)}_{m-1} + σ^{(r+1)}_m`. -/
theorem norm_adB_sigmaR_pair_sq_le (hd : 3 ≤ d) (r : ℕ) (m : ℤ) :
    ‖adB (tlB d) (m - 1) (sigmaR (r + 1) (m - 1) + sigmaR (r + 1) m)‖ ^ 2 ≤
      16 * d * ((3 / 2) ^ 2 * (17 / 18) ^ (r + 1)) := by
  have e1 : sigmaR (d := d) (r + 1) (m - 1) =
      dvec (sigLoc (r + 1) (m - 1)) (m - 1 - (r + 1 : ℕ)) (r + 1 + 2) :=
    dvec_frame (sigLoc_depOn _ _) (by push_cast; omega) (by push_cast; omega)
  have e2 : sigmaR (d := d) (r + 1) m =
      dvec (sigLoc (r + 1) m) (m - 1 - (r + 1 : ℕ)) (r + 1 + 2) :=
    dvec_frame (sigLoc_depOn _ _) (by push_cast; omega) (by push_cast; omega)
  rw [e1, e2, ← dvec_add]
  refine (norm_adB_dvec_sq_le _ ⟨by push_cast; omega, by push_cast; omega⟩ 2 (fun ω => ?_)
    (fun ω => 2 ≤ (red (pastW r (m - 1) ω)).length) ?_).trans ?_
  · have := abs_sigLoc (r + 1) (m - 1) ω; have := abs_sigLoc (r + 1) m ω
    exact (abs_add_le _ _).trans (by linarith)
  · intro ω hG hω b
    rw [sub_add_cancel] at hω ⊢
    have hp : pastW r (m - 1) (Function.update (Function.update ω (m - 1) b) m b) =
        pastW r (m - 1) ω :=
      pastW_congr fun y h1 h2 => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hω' : (Function.update (Function.update ω (m - 1) b) m b) (m - 1) =
        (Function.update (Function.update ω (m - 1) b) m b) m := by
      rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
    rw [sigLoc_pair hG hω, sigLoc_pair (by rwa [hp]) hω']
  · rw [show (16 : ℝ) * d * ((3 / 2) ^ 2 * (17 / 18) ^ (r + 1)) =
      4 * 2 ^ 2 * d * ((3 / 2) ^ 2 * (17 / 18) ^ (r + 1)) by ring]
    gcongr
    calc avg (fun u : Config d (r + 1 + 2) => if 2 ≤ (red (pastW r (m - 1)
          (ex (m - 1 - (r + 1 : ℕ)) (r + 1 + 2) u))).length then (0 : ℝ) else 1)
        ≤ avg (fun u : Config d (r + 1 + 2) => if dep u (r + 1) ≤ 2 then (1 : ℝ) else 0) := by
          refine avg_mono fun u => ?_
          by_cases h1 : 2 ≤ (red (pastW r (m - 1) (ex (m - 1 - (r + 1 : ℕ)) (r + 1 + 2) u))).length
          · rw [if_pos h1]; split_ifs <;> norm_num
          · rw [if_neg h1, if_pos]
            have e3 := length_red_pastW_succ_le r (m - 1) (ex (m - 1 - (r + 1 : ℕ)) (r + 1 + 2) u)
            rw [red_pastW_ex (by omega) u] at e3
            unfold dep; omega
      _ ≤ _ := avg_dep_le_le hd (by omega) 2

/-! ### lem:hidden(iii) -/

/-- lem:hidden(iii): `e_l` commutes with `σ_m` for `m ∉ {l, l+1}`. -/
theorem adB_sigma_eq_zero (hd : 3 ≤ d) {l m : ℤ} (h1 : m ≠ l) (h2 : m ≠ l + 1) :
    adB (tlB d) l (sigma m) = 0 := by
  rcases lt_or_gt_of_ne h1 with h | h
  · exact adB_eq_zero _ (sigma_mem_Iic hd m) (by simp; omega) (by simp; omega)
  · have hlim := ((adB (tlB d) l).continuous.tendsto _).comp (tendsto_sigmaR hd m)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (m - l).toNat] with r hr
    show (0 : Hs d) = adB (tlB d) l (sigmaR r m)
    exact (adB_sigmaR_interior (by omega) (by omega)).symm

/-- lem:hidden(iii): `e_l` commutes with `σ_l + σ_{l+1}`. -/
theorem adB_sigma_pair (hd : 3 ≤ d) (l : ℤ) :
    adB (tlB d) l (sigma l + sigma (l + 1)) = 0 := by
  have hlim : Tendsto (fun r => adB (tlB d) l (sigmaR (r + 1) l + sigmaR (r + 1) (l + 1))) atTop
      (𝓝 (adB (tlB d) l (sigma l + sigma (l + 1)))) :=
    ((adB (tlB d) l).continuous.tendsto _).comp
      (((tendsto_sigmaR hd l).comp (tendsto_add_atTop_nat 1)).add
        ((tendsto_sigmaR hd (l + 1)).comp (tendsto_add_atTop_nat 1)))
  refine tendsto_nhds_unique hlim (tendsto_zero_of_sq_le (tendsto_geom (16 * d * (3 / 2) ^ 2) 1)
    fun r => ?_)
  have := norm_adB_sigmaR_pair_sq_le hd r (l + 1)
  rw [add_sub_cancel_right] at this
  exact this.trans (le_of_eq (by ring))

/-! ### lem:hidden(iv) -/

/-- The hidden current `j^σ_l = i[e_l, σ_{l+1}]` (lem:hidden(iv)). -/
def jHid (l : ℤ) : Hs d := Complex.I • adB (tlB d) l (sigma (l + 1))

lemma adB_sigma_succ (l : ℤ) : adB (tlB d) l (sigma (l + 1)) = -(Complex.I • jHid (d := d) l) := by
  rw [jHid, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

lemma adB_sigma_self (hd : 3 ≤ d) (l : ℤ) :
    adB (tlB d) l (sigma l) = Complex.I • jHid (d := d) l := by
  have h := adB_sigma_pair hd l
  rw [map_add, add_eq_zero_iff_eq_neg] at h
  rw [h, adB_sigma_succ, neg_neg]

lemma adB_one (x : ℤ) : adB (tlB d) x (Setting.one : Hs d) = 0 :=
  adB_eq_zero _ (one_mem_HL ∅) (by simp) (by simp)

/-- The Liouvillian of the approximant `a^{(r+1)}`: only the bonds `(-r-2, -r-1)`, `(-1, 0)` and
`(0, 1)` contribute. -/
lemma Kfun_aR (r : ℕ) :
    (tlB d).Kfun (sigmaR (r + 1) 0 - (vel d : ℂ) • Setting.one) =
      adB (tlB d) (0 - r - 2) (sigmaR (r + 1) 0) + adB (tlB d) (-1) (sigmaR (r + 1) 0) +
        adB (tlB d) 0 (sigmaR (r + 1) 0) := by
  have hv : sigmaR (d := d) (r + 1) 0 - (vel d : ℂ) • Setting.one ∈
      HL (Iv (0 - (r + 1 : ℕ)) (r + 1 + 1)) :=
    Submodule.sub_mem _ (sigmaR_mem _ _) (Submodule.smul_mem _ _ (one_mem_HL _))
  rw [Kfun_eq_sum_adB _ hv]
  simp_rw [map_sub, map_smul, adB_one, smul_zero, sub_zero]
  have hsub : ({0 - (r : ℤ) - 2, -1, 0} : Finset ℤ) ⊆
      Finset.Ico (0 - ((r + 1 : ℕ) : ℤ) - 1) (0 - ((r + 1 : ℕ) : ℤ) + ((r + 1 + 1 : ℕ) : ℤ) + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Ico]; push_cast; omega
  rw [← Finset.sum_subset hsub, Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  intro x hx hx'
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
  simp only [Finset.mem_Ico] at hx
  push_cast at hx
  rcases lt_or_ge x 0 with h | h
  · exact adB_sigmaR_interior (by push_cast; omega) (by omega)
  · exact adB_eq_zero _ (sigmaR_mem_Iic _ _) (by simp; omega) (by simp; omega)

/-- lem:hidden(iv): `a ∈ D(K)` and `K a = i(j^σ_0 - j^σ_{-1})`. -/
theorem graphK_aHid (hd : 3 ≤ d) :
    GraphK (tlB d) (aHid (d := d)) (Complex.I • (jHid 0 - jHid (-1))) := by
  refine ⟨fun r => sigmaR (r + 1) 0 - (vel d : ℂ) • Setting.one, fun r => ?_,
    (tendsto_aR hd).comp (tendsto_add_atTop_nat 1), ?_⟩
  · exact Submodule.sub_mem _ (sigmaR_mem_Loc _ _) (Submodule.smul_mem _ _ one_mem_Loc)
  · simp_rw [Kfun_aR]
    have h1 : Tendsto (fun r : ℕ => adB (tlB d) (0 - r - 2) (sigmaR (d := d) (r + 1) 0)) atTop
        (𝓝 0) :=
      tendsto_zero_of_sq_le (tendsto_geom (4 * d * (3 / 2) ^ 3) 2) fun r =>
        (norm_adB_sigmaR_left_sq_le hd r 0).trans (le_of_eq (by ring))
    have h2 := ((adB (tlB d) (-1)).continuous.tendsto _).comp
      ((tendsto_sigmaR (d := d) hd 0).comp (tendsto_add_atTop_nat 1))
    have h3 := ((adB (tlB d) 0).continuous.tendsto _).comp
      ((tendsto_sigmaR (d := d) hd 0).comp (tendsto_add_atTop_nat 1))
    have e : adB (tlB d) (-1) (sigma (d := d) 0) = -(Complex.I • jHid (-1)) := by
      have := adB_sigma_succ (d := d) (-1)
      rwa [show (-1 : ℤ) + 1 = 0 by norm_num] at this
    have := (h1.add h2).add h3
    rw [zero_add, e, adB_sigma_self hd 0] at this
    have heq : Complex.I • (jHid (d := d) 0 - jHid (-1)) =
        -(Complex.I • jHid (-1)) + Complex.I • jHid 0 := by
      rw [smul_sub]; abel
    rw [heq]; exact this

end Kpz.Singlet
