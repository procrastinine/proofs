import Kpz.Singlet.HiddenComm

/-!
# The hidden current (lem:hidden(iv))

Properties of the hidden current `j^σ_l = i[e_l, σ_{l+1}]`, proved for the local approximants
`i[e_l, σ^{(r+1)}_{l+1}]` and passed to the limit:

* `jR_entries`: the commutator has nonzero matrix elements only between configurations that
  differ exactly at the sites `l, l+1`;
* `EL_jHid`: its normalized partial trace over the site `l+1` vanishes, and `jHat_mem_Kf`:
  `ĵ = 𝖲^{-1} j^σ_0 ∈ 𝒦_f`;
* `norm_jHid_sq`: `‖j^σ_l‖² = 8(d-1)/d²`;
* `inner_jHid`: distinct translates are orthogonal; `Sh_jHid`: translation covariance.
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

theorem Sh_jHid (hd : 3 ≤ d) (l n : ℤ) : Sh n (jHid (d := d) l) = jHid (l + n) := by
  unfold jHid
  rw [LinearIsometryEquiv.map_smul, ← adB_Sh, Sh_sigma hd, show l + 1 + n = l + n + 1 by ring]

lemma tendsto_jR (hd : 3 ≤ d) (l : ℤ) :
    Tendsto (fun r => Complex.I • adB (tlB d) l (sigmaR (r + 1) (l + 1))) atTop
      (𝓝 (jHid (d := d) l)) :=
  ((((adB (tlB d) l).continuous.tendsto _).comp
    ((tendsto_sigmaR hd (l + 1)).comp (tendsto_add_atTop_nat 1)))).const_smul Complex.I

lemma frame_jR (r : ℕ) (l : ℤ) :
    l + 1 - ((r + 1 : ℕ) : ℤ) ≤ l ∧ l + 1 < l + 1 - ((r + 1 : ℕ) : ℤ) + ((r + 1 + 1 : ℕ) : ℤ) := by
  push_cast; omega

/-! ### Matrix elements -/

/-- Two configurations connected by the generators of two different bonds are equal. -/
lemma eq_of_tl_tl {L : ℕ} {i1 j1 i2 j2 : Fin L} (hj1 : j1.val = i1.val + 1)
    (hj2 : j2.val = i2.val + 1) (h12 : i1 ≠ i2) {k w : Config d L}
    (h1 : (tl i1 j1 : Op d L) k w ≠ 0) (h2 : (tl i2 j2 : Op d L) k w ≠ 0) : k = w := by
  have c1 : k i1 = k j1 ∧ w i1 = w j1 ∧ AgreeOff k w i1 j1 := by
    by_contra hc; rw [tl_apply, if_neg hc] at h1; exact h1 rfl
  have c2 : k i2 = k j2 ∧ w i2 = w j2 ∧ AgreeOff k w i2 j2 := by
    by_contra hc; rw [tl_apply, if_neg hc] at h2; exact h2 rfl
  obtain ⟨a1, b1, o1⟩ := c1
  obtain ⟨a2, b2, o2⟩ := c2
  have hv : i1.val ≠ i2.val := fun e => h12 (Fin.ext e)
  funext z
  by_cases hz1 : z = i1 ∨ z = j1
  swap
  · push Not at hz1; exact o1 z hz1.1 hz1.2
  by_cases hz2 : z = i2 ∨ z = j2
  swap
  · push Not at hz2; exact o2 z hz2.1 hz2.2
  rcases hz1 with e1 | e1 <;> rcases hz2 with e2 | e2 <;> subst e1
  · exact absurd e2 h12
  · have hv' : z.val = i2.val + 1 := by rw [e2, hj2]
    rw [a1, o2 j1 (fun e => by have := congrArg Fin.val e; omega)
      (fun e => by have := congrArg Fin.val e; omega), ← b1]
  · have hv' : i2.val = i1.val + 1 := by rw [← e2, hj1]
    rw [← a1, o2 i1 (fun e => by have := congrArg Fin.val e; omega)
      (fun e => by have := congrArg Fin.val e; omega), b1]
  · exfalso; have := congrArg Fin.val e2; omega

/-- The commutator `[e_x, D]` of a diagonal `D` in the frame `[a, a+L)`: it is `emb` of a matrix
whose nonzero elements connect configurations that agree off the sites `x, x+1` and differ at
both. -/
theorem adB_dvec_entries (f : ICfg d → ℝ) {a x : ℤ} {L : ℕ} (hx : a ≤ x ∧ x + 1 < a + L) :
    ∃ Y : Matrix (Config d L) (Config d L) ℂ, adB (tlB d) x (dvec f a L) = Setting.emb a L Y ∧
      ∀ w w', Y w w' ≠ 0 → (∀ k : Fin L, a + (k : ℕ) ≠ x → a + (k : ℕ) ≠ x + 1 → w k = w' k) ∧
        w ⟨(x - a).toNat, by omega⟩ ≠ w' ⟨(x - a).toNat, by omega⟩ ∧
        w ⟨(x - a).toNat + 1, by omega⟩ ≠ w' ⟨(x - a).toNat + 1, by omega⟩ := by
  refine ⟨_, adB_dvec f hx, fun w w' h => ?_⟩
  rw [comm_tl_diag_apply] at h
  have hc : w ⟨(x - a).toNat, by omega⟩ = w ⟨(x - a).toNat + 1, by omega⟩ ∧
      w' ⟨(x - a).toNat, by omega⟩ = w' ⟨(x - a).toNat + 1, by omega⟩ ∧
      AgreeOff w w' ⟨(x - a).toNat, by omega⟩ ⟨(x - a).toNat + 1, by omega⟩ := by
    by_contra hc; rw [tl_apply, if_neg hc, zero_mul] at h; exact h rfl
  obtain ⟨h1, h2, h3⟩ := hc
  have hne : w ≠ w' := by rintro rfl; rw [sub_self, mul_zero] at h; exact h rfl
  have h0 : w ⟨(x - a).toNat, by omega⟩ ≠ w' ⟨(x - a).toNat, by omega⟩ := by
    intro e; apply hne; funext k
    by_cases hk : k = ⟨(x - a).toNat, by omega⟩
    · rw [hk, e]
    by_cases hk' : k = ⟨(x - a).toNat + 1, by omega⟩
    · rw [hk', ← h1, e, h2]
    exact h3 k hk hk'
  refine ⟨fun k hk hk' => h3 k (fun e => hk ?_) (fun e => hk' ?_), h0, ?_⟩
  · rw [e]; simp; omega
  · rw [e]; simp; omega
  · rw [← h1, ← h2]; exact h0

/-- lem:hidden(iv), matrix elements: for every `r` the commutator `[e_l, σ^{(r+1)}_{l+1}]` is
`emb` of a matrix of the frame `[l-r, l+1]` whose nonzero elements connect configurations that
differ exactly at the sites `l, l+1` (positions `r, r+1` of the frame). -/
theorem jR_entries (r : ℕ) (l : ℤ) :
    ∃ Y : Matrix (Config d (r + 1 + 1)) (Config d (r + 1 + 1)) ℂ,
      adB (tlB d) l (sigmaR (r + 1) (l + 1)) = Setting.emb (l + 1 - (r + 1 : ℕ)) (r + 1 + 1) Y ∧
      ∀ w w', Y w w' ≠ 0 → (∀ k : Fin (r + 1 + 1), k.val ≠ r → k.val ≠ r + 1 → w k = w' k) ∧
        w ⟨r, by omega⟩ ≠ w' ⟨r, by omega⟩ ∧ w ⟨r + 1, by omega⟩ ≠ w' ⟨r + 1, by omega⟩ := by
  obtain ⟨Y, hY, hY'⟩ := adB_dvec_entries (sigLoc (d := d) (r + 1) (l + 1)) (frame_jR r l)
  refine ⟨Y, hY, fun w w' h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hY' w w' h
  have e0 : (l - (l + 1 - ((r + 1 : ℕ) : ℤ))).toNat = r := by omega
  refine ⟨fun k hk hk' => h1 k (by push_cast; omega) (by push_cast; omega), ?_, ?_⟩
  · convert h2 using 2 <;> exact Fin.ext e0.symm
  · convert h3 using 2 <;> exact Fin.ext (by simp only; omega)

/-! ### The partial trace over the site `l+1` -/

/-- If `Y` vanishes between configurations with equal letter at `j`, its coefficients on the
products with the identity letter at `j` vanish. -/
lemma cf_eq_zero_of_offdiag {r : ℕ} (Y : Matrix (Config d r) (Config d r) ℂ) {j : Fin r}
    (hY : ∀ w w', w j = w' j → Y w w' = 0) (v : Fin r → Lt d) (hv : v j = 0) : cf v Y = 0 := by
  unfold cf
  have : trace ((Fv v)ᴴ * Y) = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun w' _ => ?_
    by_cases h : w' j = w j
    · rw [hY w' w h, mul_zero]
    · have : Fv v w' w = 0 := by
        unfold Fv CurrentBound.tpv
        exact Finset.prod_eq_zero (Finset.mem_univ j)
          (by show fL (v j) (w' j) (w j) = 0; rw [hv, fL_zero, Matrix.one_apply, if_neg h])
      rw [this, star_zero, zero_mul]
  rw [this, mul_zero]

/-- The normalized partial trace over the right site of the bond of `[e_x, D]` vanishes for
every diagonal `D`. -/
theorem EL_adB_dvec_right (f : ICfg d → ℝ) {a x : ℤ} {L : ℕ} (hx : a ≤ x ∧ x + 1 < a + L) :
    EL {y | y ≠ x + 1} (adB (tlB d) x (dvec f a L)) = 0 := by
  rw [adB_dvec f hx]
  refine EL_eq_zero_of_apply fun w hw => ?_
  by_cases hs : SuppIn (Iv a L) w
  · obtain ⟨v, rfl⟩ := suppIn_iff_exists.1 hs
    rw [emb_apply_wd]
    refine cf_eq_zero_of_offdiag _ (j := ⟨(x - a).toNat + 1, by omega⟩) (fun w w' h => ?_) v ?_
    · rw [comm_tl_diag_apply, tl_apply]
      split_ifs with hc
      · obtain ⟨h1, h2, h3⟩ := hc
        have : w = w' := funext fun k => by
          by_cases hk : k = ⟨(x - a).toNat, by omega⟩
          · rw [hk, h1, h, ← h2]
          by_cases hk' : k = ⟨(x - a).toNat + 1, by omega⟩
          · rw [hk', h]
          exact h3 k hk hk'
        rw [this, sub_self, mul_zero]
      · rw [zero_mul]
    · have := wd_apply_add a v ⟨(x - a).toNat + 1, by omega⟩
      rw [show a + (((⟨(x - a).toNat + 1, by omega⟩ : Fin L) : ℕ) : ℤ) = x + 1 by simp; omega]
        at this
      rw [← this]
      by_contra hne
      exact hw (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hne)) rfl
  · rw [emb_apply_out _ _ hs]

/-- lem:hidden(iv): the normalized partial trace of `j^σ_l` over the site `l+1` vanishes. -/
theorem EL_jHid (hd : 3 ≤ d) (l : ℤ) : EL {y | y ≠ l + 1} (jHid (d := d) l) = 0 := by
  have hlim := ((EL {y | y ≠ l + 1}).continuous.tendsto _).comp (tendsto_jR (d := d) hd l)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_))
  show (0 : Hs d) = EL _ (Complex.I • adB (tlB d) l (sigmaR (r + 1) (l + 1)))
  rw [map_smul, sigmaR, EL_adB_dvec_right _ (frame_jR r l), smul_zero]

lemma jHid_apply_eq_zero (hd : 3 ≤ d) {l : ℤ} {w : Word d} (hw : w (l + 1) = 0) :
    (jHid (d := d) l : Word d → ℂ) w = 0 := by
  have h := congrArg (fun v : Hs d => (v : Word d → ℂ) w) (EL_jHid hd l)
  have hs : SuppIn {y | y ≠ l + 1} w := fun y hy => by
    simp only [Set.mem_setOf_eq]; rintro rfl; exact (Finsupp.mem_support_iff.1 hy) hw
  simp only at h
  rw [EL, cproj_apply_pos _ hs] at h
  simpa using h

lemma jHid_mem_Iic (hd : 3 ≤ d) (l : ℤ) : jHid (d := d) l ∈ HL (Set.Iic (l + 1)) :=
  Submodule.smul_mem _ _ (HL_mono (fun y hy => by
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    simp only [Set.mem_Iic]; omega) (adB_mem _ (sigma_mem_Iic hd (l + 1)) l))

/-- `ĵ = 𝖲^{-1} j^σ_0` (lem:hidden(iv)). -/
def jHat : Hs d := Sh (-1) (jHid 0)

/-- lem:hidden(iv): `ĵ ∈ 𝒦_f`. -/
theorem jHat_mem_Kf (hd : 3 ≤ d) : jHat (d := d) ∈ Kf d := by
  intro w hw
  rw [jHat, Sh_apply, neg_neg]
  have h : ¬ Rm 1 (shW 1 w) := by rw [rm_shW, sub_self]; exact hw
  by_cases h1 : (shW 1 w) (0 + 1) = 0
  · exact jHid_apply_eq_zero hd h1
  · exact jHid_mem_Iic hd 0 _ fun hs => h ⟨by simpa using h1, by simpa using hs⟩

/-! ### The norm of the hidden current -/

lemma sigLoc_cur (r : ℕ) (l : ℤ) (u : Config d (r + 1 + 1)) (p q : Fin (r + 1 + 1))
    (hp : p.val = r) (hq : q.val = r + 1) :
    sigLoc (r + 1) (l + 1) (ex (l + 1 - (r + 1 : ℕ)) (r + 1 + 1) u) =
      if u q = tgt (push (stk u r) (u p)) then -1 else 1 := by
  rw [sigLoc_ex (by omega), stk_succ u (show r < r + 1 + 1 by omega)]
  have e1 : (⟨r + 1, by omega⟩ : Fin (r + 1 + 1)) = q := Fin.ext hq.symm
  have e2 : (⟨r, by omega⟩ : Fin (r + 1 + 1)) = p := Fin.ext hp.symm
  rw [e1, e2]

lemma psi_good {s : List (Fin d)} (hs : Reduced s) (h2 : 2 ≤ s.length) (b : Fin d) :
    (if b = tgt (push s b) then (-1 : ℝ) else 1) = if b = tgt s then 1 else -1 := by
  have hne : s ≠ [] := by rintro rfl; simp at h2
  by_cases hb : b = tgt s
  · rw [if_neg, if_pos hb]
    rw [hb]; exact fun e => tgt_push_tgt hs h2 e.symm
  · rw [if_pos (tgt_push_of_ne hb hne).symm, if_neg hb]

lemma sum_psi_good (t c : Fin d) :
    ∑ b : Fin d, ((if b = t then (1 : ℝ) else -1) - (if c = t then 1 else -1)) ^ 2 =
      if c = t then 4 * ((d : ℝ) - 1) else 4 := by
  have : ∀ b : Fin d, ((if b = t then (1 : ℝ) else -1) - (if c = t then 1 else -1)) ^ 2 =
      if b = t then (if c = t then 0 else 4) else (if c = t then 4 else 0) := by
    intro b; split_ifs <;> norm_num
  simp_rw [this]; rw [sum_ite_letter]; split_ifs <;> ring

lemma sum_psi_le (s : List (Fin d)) (c : Fin d) :
    ∑ b : Fin d, ((if b = tgt (push s b) then (-1 : ℝ) else 1) -
      (if c = tgt (push s c) then -1 else 1)) ^ 2 ≤ 4 * (d : ℝ) := by
  calc _ ≤ ∑ _b : Fin d, (4 : ℝ) := Finset.sum_le_sum fun b _ => by split_ifs <;> norm_num
    _ = 4 * d := by simp; ring

lemma avg_curH {r : ℕ} (p q : Fin (r + 1 + 1)) (hp : p.val = r) (hq : q.val = r + 1) :
    avg (fun w : Config d (r + 1 + 1) => if w p = w q then
      (if w p = tgt (stk w r) then 4 * ((d : ℝ) - 1) else 4) else 0) =
      8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
  have hpq : p ≠ q := by intro h; rw [h] at hp; omega
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [avg_update hd0 q]
  have e1 : ∀ w : Config d (r + 1 + 1),
      (∑ c, (if (Function.update w q c) p = (Function.update w q c) q then
        (if (Function.update w q c) p = tgt (stk (Function.update w q c) r) then
          4 * ((d : ℝ) - 1) else 4) else 0)) / d =
      (if w p = tgt (stk w r) then 4 * ((d : ℝ) - 1) else 4) / d := by
    intro w
    simp_rw [Function.update_self, Function.update_of_ne hpq,
      stk_update_of_le w (show r ≤ q.val by omega)]
    rw [Finset.sum_ite_eq]; simp
  simp_rw [e1]
  rw [avg_update hd0 p]
  have e2 : ∀ w : Config d (r + 1 + 1),
      (∑ c, (if (Function.update w p c) p = tgt (stk (Function.update w p c) r) then
        4 * ((d : ℝ) - 1) else 4) / d) / d = 8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
    intro w
    simp_rw [Function.update_self, stk_update_of_le w (show r ≤ p.val by omega)]
    rw [← Finset.sum_div, sum_ite_letter]; field_simp; ring
  simp_rw [e2]; exact avg_const hd0 _

lemma abs_avg_le {L : ℕ} (G : Config d L → ℝ) : |avg G| ≤ avg fun w => |G w| := by
  unfold avg
  rw [abs_div, abs_of_pos (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))) L : (0 : ℝ) < (d : ℝ) ^ L)]
  gcongr
  exact Finset.abs_sum_le_sum_abs _ _

/-- The square norm of the approximate current is `8(d-1)/d²` up to the probability that the
walk of the past is near the root. -/
theorem abs_norm_jR_sq_sub_le (hd : 3 ≤ d) (r : ℕ) (l : ℤ) :
    |‖adB (tlB d) l (sigmaR (r + 1) (l + 1))‖ ^ 2 - 8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2| ≤
      4 * (d : ℝ) * ((3 / 2) * (17 / 18) ^ r) := by
  set p : Fin (r + 1 + 1) := ⟨r, by omega⟩ with hp
  set q : Fin (r + 1 + 1) := ⟨r + 1, by omega⟩ with hq
  have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; simp [hp, hq] at this
  rw [sigmaR, adB_dvec _ (frame_jR r l)]
  have hi : (⟨(l - (l + 1 - ((r + 1 : ℕ) : ℤ))).toNat, by omega⟩ : Fin (r + 1 + 1)) = p :=
    Fin.ext (by simp only [hp]; omega)
  have hj : (⟨(l - (l + 1 - ((r + 1 : ℕ) : ℤ))).toNat + 1, by omega⟩ : Fin (r + 1 + 1)) = q :=
    Fin.ext (by simp only [hq]; omega)
  rw [hi, hj, norm_emb_comm_sq hpq, ← avg_curH (d := d) p q rfl rfl, ← avg_sub]
  refine (abs_avg_le _).trans ?_
  have hb := avg_dep_le_le (L := r + 1 + 1) hd (show r ≤ r + 1 + 1 by omega) 1
  rw [pow_one] at hb
  calc _ ≤ avg (fun w : Config d (r + 1 + 1) => 4 * d * (if dep w r ≤ 1 then (1 : ℝ) else 0)) := by
        refine avg_mono fun w => ?_
        have hF : ∀ b, sigLoc (r + 1) (l + 1) (ex (l + 1 - (r + 1 : ℕ)) (r + 1 + 1)
            (setPair w p q b)) = if b = tgt (push (stk w r) b) then -1 else 1 := by
          intro b
          rw [sigLoc_cur r l _ p q rfl rfl, setPair_right, setPair_left hpq,
            stk_congr_lt (w' := w) fun k hk => setPair_of_ne (fun e => by
              rw [e] at hk; simp [hp] at hk) (fun e => by rw [e] at hk; simp [hq] at hk) w b]
        simp only [hF]
        by_cases hw : w p = w q
        · have hFw : sigLoc (r + 1) (l + 1) (ex (l + 1 - (r + 1 : ℕ)) (r + 1 + 1) w) =
              if w p = tgt (push (stk w r) (w p)) then -1 else 1 := by
            rw [sigLoc_cur r l _ p q rfl rfl, hw]
          rw [if_pos hw, if_pos hw, hFw]
          by_cases hg : 2 ≤ (stk w r).length
          · simp_rw [psi_good (reduced_stk w r) hg]
            rw [sum_psi_good, sub_self, abs_zero]
            positivity
          · have h1 : dep w r ≤ 1 := by unfold dep; omega
            rw [if_pos h1, mul_one]
            have e3 := sum_psi_le (stk w r) (w p)
            have e4 : 0 ≤ ∑ b : Fin d, ((if b = tgt (push (stk w r) b) then (-1 : ℝ) else 1) -
                (if w p = tgt (push (stk w r) (w p)) then -1 else 1)) ^ 2 :=
              Finset.sum_nonneg fun b _ => sq_nonneg _
            have e5 : (if w p = tgt (stk w r) then 4 * ((d : ℝ) - 1) else 4) ≤ 4 * d := by
              have : (3 : ℝ) ≤ d := by exact_mod_cast hd
              split_ifs <;> linarith
            have e6 : (0 : ℝ) ≤ (if w p = tgt (stk w r) then 4 * ((d : ℝ) - 1) else 4) := by
              have : (3 : ℝ) ≤ d := by exact_mod_cast hd
              split_ifs <;> linarith
            rw [abs_le]; constructor <;> linarith
        · rw [if_neg hw, if_neg hw, sub_self, abs_zero]; positivity
    _ = 4 * d * avg (fun w : Config d (r + 1 + 1) => if dep w r ≤ 1 then (1 : ℝ) else 0) :=
        avg_mul_left _ _
    _ ≤ 4 * d * ((3 / 2) * (17 / 18) ^ r) := by gcongr

/-- lem:hidden(iv): `‖j^σ_l‖² = 8(d-1)/d²`. -/
theorem norm_jHid_sq (hd : 3 ≤ d) (l : ℤ) :
    ‖jHid (d := d) l‖ ^ 2 = 8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
  have hlim1 : Tendsto (fun r : ℕ => ‖adB (tlB d) l (sigmaR (r + 1) (l + 1))‖ ^ 2) atTop
      (𝓝 (‖adB (tlB d) l (sigma (l + 1))‖ ^ 2)) :=
    ((continuous_norm.tendsto _).comp (((adB (tlB d) l).continuous.tendsto _).comp
      ((tendsto_sigmaR hd (l + 1)).comp (tendsto_add_atTop_nat 1)))).pow 2
  have hlim2 : Tendsto (fun r : ℕ => ‖adB (tlB d) l (sigmaR (r + 1) (l + 1))‖ ^ 2) atTop
      (𝓝 (8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun r => ?_) (tendsto_geom (4 * d * (3 / 2)) 0)
    rw [Real.norm_eq_abs]
    exact (abs_norm_jR_sq_sub_le hd r l).trans (le_of_eq (by ring))
  rw [jHid, norm_smul, Complex.norm_I, one_mul]
  exact tendsto_nhds_unique hlim1 hlim2

/-! ### Orthogonality of the translates -/

lemma inner_jR_eq_zero (r : ℕ) {l l' : ℤ} (h : l < l') :
    ⟪adB (tlB d) l (sigmaR (r + 1) (l + 1)), adB (tlB d) l' (sigmaR (r + 1) (l' + 1))⟫_ℂ = 0 := by
  set a : ℤ := l - r with ha
  set L : ℕ := (l' - l).toNat + r + 2 with hL
  have e1 : sigmaR (d := d) (r + 1) (l + 1) = dvec (sigLoc (r + 1) (l + 1)) a L :=
    dvec_frame (sigLoc_depOn _ _) (by push_cast; omega) (by push_cast; omega)
  have e2 : sigmaR (d := d) (r + 1) (l' + 1) = dvec (sigLoc (r + 1) (l' + 1)) a L :=
    dvec_frame (sigLoc_depOn _ _) (by push_cast; omega) (by push_cast; omega)
  rw [e1, e2, adB_dvec _ (show a ≤ l ∧ l + 1 < a + L by omega),
    adB_dvec _ (show a ≤ l' ∧ l' + 1 < a + L by omega), inner_emb]
  rw [mul_eq_zero]; right
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun k _ => ?_
  rw [comm_tl_diag_apply, comm_tl_diag_apply]
  by_cases h1 : (tl (⟨(l - a).toNat, by omega⟩ : Fin L) ⟨(l - a).toNat + 1, by omega⟩ : Op d L) k w = 0
  · rw [h1]; simp
  by_cases h2 : (tl (⟨(l' - a).toNat, by omega⟩ : Fin L) ⟨(l' - a).toNat + 1, by omega⟩ : Op d L) k w = 0
  · rw [h2]; simp
  have := eq_of_tl_tl rfl rfl (fun e => by have := congrArg Fin.val e; simp at this; omega) h1 h2
  rw [this, sub_self, mul_zero, star_zero, zero_mul]

/-- lem:hidden(iv): distinct translates of the hidden current are orthogonal. -/
theorem inner_jHid (hd : 3 ≤ d) {l l' : ℤ} (h : l ≠ l') : ⟪jHid (d := d) l, jHid l'⟫_ℂ = 0 := by
  wlog hlt : l < l' generalizing l l'
  · rw [← inner_conj_symm (𝕜 := ℂ), this (Ne.symm h) (by omega), map_zero]
  have hlim := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_jR (d := d) hd l) (tendsto_jR hd l')
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_))
  show (0 : ℂ) = ⟪Complex.I • adB (tlB d) l (sigmaR (r + 1) (l + 1)),
    Complex.I • adB (tlB d) l' (sigmaR (r + 1) (l' + 1))⟫_ℂ
  rw [inner_smul_left, inner_smul_right, inner_jR_eq_zero r hlt]; simp

/-! ### lem:hidden -/

/-- lem:hidden, with the hidden density `σ_m` represented as the limit in `ℋ` of its local
approximants `σ^{(r)}_m` (`sigma`, `sigmaR`) and the law of (i) stated for the approximants.

(i) the approximants `σ^{(r)}_j, …, σ^{(r)}_{j+n-1}` are independent with `P(σ^{(r)} = -1) = 1/d`
for every `r` (`tau_evtLoc`); `σ_m` is a function of the letters at sites `≤ m` and
`𝖲^n σ_m = σ_{m+n}`; `τ(a_j) = 0`, `‖a_j‖² = 1 - v² = 4(d-1)/d²`, `E_{(-∞,j-1]} a_j = 0`, and
`a ∈ 𝒦_f`;
(ii) `σ^{(r)}_m ∈ 𝔄_{[m-r,m]}` has values `±1`, `E_{(-∞,m-1]} σ^{(r)}_m = v`, and
`‖σ^{(r)}_m - σ_m‖² ≤ C (17/18)^r` (four times the probability that they differ);
(iii) `[e_l, σ_m] = 0` for `m ∉ {l, l+1}` and `[e_l, σ_l + σ_{l+1}] = 0`;
(iv) `a ∈ D(K)` with `K a = i(j^σ_0 - j^σ_{-1})`; the normalized partial trace of `j^σ_0` over
the site `1` vanishes; `ĵ = 𝖲^{-1} j^σ_0 ∈ 𝒦_f`; `‖j^σ_0‖² = 8(d-1)/d²`; distinct translates
of `j^σ_0` are orthogonal. The matrix elements of the approximants of `j^σ_0` connect only
configurations differing exactly at the sites `0, 1` (`jR_entries`). -/
theorem hiddenDensity (hd : 3 ≤ d) :
    -- (i)
    (∀ (r : ℕ) (j : ℤ) (n : ℕ) (s : Fin n → Bool),
      tau (dvec (evtLoc (d := d) r j n s) (j - r) (r + n)) = ((∏ i, sgnProb d (s i) : ℝ) : ℂ)) ∧
    (∀ m : ℤ, sigma (d := d) m ∈ HL (Set.Iic m)) ∧
    (∀ m n : ℤ, Sh n (sigma (d := d) m) = sigma (m + n)) ∧
    (∀ j : ℤ, tau (aDen (d := d) j) = 0 ∧
      ‖aDen (d := d) j‖ ^ 2 = 4 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 ∧
      EL (Set.Iic (j - 1)) (aDen (d := d) j) = 0) ∧
    aHid (d := d) ∈ Kf d ∧
    -- (ii)
    (∀ (r : ℕ) (m : ℤ), sigmaR (d := d) r m ∈ HL (Iv (m - r) (r + 1)) ∧
      (∀ ω : ICfg d, sigLoc r m ω = -1 ∨ sigLoc r m ω = 1) ∧
      EL (Set.Iic (m - 1)) (sigmaR (d := d) r m) = (vel d : ℂ) • Setting.one) ∧
    (∃ C : ℝ, ∀ (r : ℕ) (m : ℤ), ‖sigmaR (d := d) r m - sigma m‖ ^ 2 ≤ C * (17 / 18) ^ r) ∧
    -- (iii)
    (∀ l m : ℤ, m ≠ l → m ≠ l + 1 → adB (tlB d) l (sigma m) = 0) ∧
    (∀ l : ℤ, adB (tlB d) l (sigma l + sigma (l + 1)) = 0) ∧
    -- (iv)
    GraphK (tlB d) (aHid (d := d)) (Complex.I • (jHid 0 - jHid (-1))) ∧
    EL {y | y ≠ 1} (jHid (d := d) 0) = 0 ∧ jHat (d := d) ∈ Kf d ∧
    ‖jHid (d := d) 0‖ ^ 2 = 8 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 ∧
    (∀ l : ℤ, Sh l (jHid (d := d) 0) = jHid l) ∧
    (∀ l l' : ℤ, l ≠ l' → ⟪jHid (d := d) l, jHid l'⟫_ℂ = 0) := by
  refine ⟨tau_evtLoc, sigma_mem_Iic hd, Sh_sigma hd, fun j => ⟨tau_aDen hd j, ?_, EL_aDen hd j⟩,
    aHid_mem_Kf hd, fun r m => ⟨sigmaR_mem r m, sigLoc_cases r m, EL_sigmaR r m⟩,
    sigmaR_sub_sigma_sq_le hd, fun l m h1 h2 => adB_sigma_eq_zero hd h1 h2, adB_sigma_pair hd,
    graphK_aHid hd, ?_, jHat_mem_Kf hd, norm_jHid_sq hd 0, fun l => ?_,
    fun l l' h => inner_jHid hd h⟩
  · rw [(norm_aDen_sq hd j).1, (norm_aDen_sq hd j).2]
  · simpa using EL_jHid (d := d) hd 0
  · simpa using Sh_jHid (d := d) hd 0 l

end Kpz.Singlet
