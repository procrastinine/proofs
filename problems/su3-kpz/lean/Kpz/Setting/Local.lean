import Kpz.Setting.Support
import Kpz.CurrentBound.Covariance
import Kpz.CurrentBound.SiteTrace

/-!
# Local operators in `ℓ²(words)`

The local algebra of the interval `I = [a, a+r-1]` is `Kpz.Lax`'s `Matrix (Cfg d r) (Cfg d r) ℂ`
(site `j : Fin r` ↔ `a + j`).

* `Fv v = ⊗_j fL (v j)` (`Kpz.Lax`'s `tpv`): the product (word) basis of `Alg_I`; `trace_Fv`:
  `Tr(Fv v^* Fv v') = d^r δ_{vv'}`; `complete`: `Y = Σ_v cf v Y • Fv v` with
  `cf v Y = d^{-r} Tr(Fv v^* Y)` (`= ⟨f_w, Y⟩`, sec:setting).
* `wd a v` — the word with letter `v j` at `a + j`.
* `emb a r Y` — the embedding `Alg_I → ℋ`, `Y ↦ Σ_v cf v Y • e_{wd a v}`. It is isometric for
  `Kpz.Lax`'s normalized Hilbert–Schmidt norm `nrmA` (`norm_emb`, `inner_emb`).
* `toMat a r` — the inverse on `ℋ_I`: `emb a r (toMat a r x) = E_I x` (`emb_toMat`),
  `toMat a r (emb a r Y) = Y` (`toMat_emb`).
* `emb_ptr` — on embedded operators the conditional expectation is the normalized partial trace:
  `E_{ℤ ∖ {a+j}} (emb a r Y) = emb a r (ptr_j Y)` (sec:setting).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Complex Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound

variable {d : ℕ} [NeZero d] {r : ℕ}

/-! ### Single-site completeness of the Weyl letters -/

lemma sum_fL_mul_conj (i j i' j' : Fin d) :
    ∑ a : Lt d, fL a i j * star (fL a i' j') = if i = i' ∧ j = j' then (d : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [fL_apply]
  by_cases hp : i - j = i' - j'
  · rw [Finset.sum_eq_single (i - j)]
    · have h1 : i = j + (i - j) := by abel
      have h2 : i' = j' + (i - j) := by rw [hp]; abel
      simp only [if_pos h1, if_pos h2]
      have e : ∀ q : Fin d, om d ^ ((q : ℕ) * (j : ℕ)) * star (om d ^ ((q : ℕ) * (j' : ℕ)))
          = (star (om d) ^ (j' : ℕ) * om d ^ (j : ℕ)) ^ (q : ℕ) := by
        intro q; rw [star_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j' : ℕ), mul_comm (j : ℕ),
          mul_comm]
      simp_rw [e]
      have hζ : (star (om d) ^ (j' : ℕ) * om d ^ (j : ℕ)) ^ d = 1 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (j' : ℕ), mul_comm (j : ℕ), pow_mul, pow_mul,
          ← star_pow, om_pow_d]; simp
      rw [geom_fin _ hζ]
      by_cases hjj : j = j'
      · subst hjj
        have : i = i' := by have := congrArg (· + j) hp; simpa using this
        rw [if_pos ((star_pow_mul_pow_eq_one_iff _ _).2 rfl), if_pos ⟨this, rfl⟩]
      · rw [if_neg (fun h => hjj ((star_pow_mul_pow_eq_one_iff _ _).1 h).symm),
          if_neg (fun h => hjj h.2)]
    · intro p _ hp'
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg]; · simp
      intro h; apply hp'; rw [h]; abel
    · simp
  · rw [if_neg (fun h => hp (by rw [h.1, h.2]))]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : i = j + p
    · rw [if_neg (show ¬ i' = j' + p from fun h2 => hp (by rw [h1, h2]; abel))]; simp
    · rw [if_neg h1]; simp

/-! ### The product basis -/

/-- The product basis element `⊗_j fL (v j)` of `Alg_I`. -/
def Fv (v : Fin r → Lt d) : Matrix (Cfg d r) (Cfg d r) ℂ := tpv (fun j => fL (v j))

lemma trace_tpv (gs : Fin r → Matrix (Fin d) (Fin d) ℂ) : trace (tpv gs) = ∏ j, trace (gs j) := by
  simp only [trace, diag_apply, tpv]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma Fv_zero : Fv (0 : Fin r → Lt d) = 1 := by
  unfold Fv; simp only [Pi.zero_apply, fL_zero]; exact tpv_one

lemma trace_Fv (v v' : Fin r → Lt d) :
    trace ((Fv v)ᴴ * Fv v') = if v = v' then (d : ℂ) ^ r else 0 := by
  unfold Fv
  rw [tpv_conjTranspose, tpv_mul, trace_tpv]
  simp only [trace_fL]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ : ∃ j, v j ≠ v' j := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)

/-- `cf v Y = d^{-r} Tr(Fv v^* Y)`: the coefficient of `Y` on the word `v`. -/
def cf (v : Fin r → Lt d) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : ℂ :=
  ((d : ℂ) ^ r)⁻¹ * trace ((Fv v)ᴴ * Y)

lemma cf_add (v : Fin r → Lt d) (Y Y' : Matrix (Cfg d r) (Cfg d r) ℂ) :
    cf v (Y + Y') = cf v Y + cf v Y' := by unfold cf; rw [Matrix.mul_add, trace_add, mul_add]

lemma cf_smul (v : Fin r → Lt d) (c : ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    cf v (c • Y) = c * cf v Y := by unfold cf; rw [Matrix.mul_smul, trace_smul, smul_eq_mul]; ring

lemma cf_sum {ι : Type*} (t : Finset ι) (v : Fin r → Lt d) (Y : ι → Matrix (Cfg d r) (Cfg d r) ℂ) :
    cf v (∑ i ∈ t, Y i) = ∑ i ∈ t, cf v (Y i) := by
  unfold cf; rw [Matrix.mul_sum, trace_sum, Finset.mul_sum]

/-- `cf` as a linear functional. -/
def cfL (v : Fin r → Lt d) : Matrix (Cfg d r) (Cfg d r) ℂ →ₗ[ℂ] ℂ where
  toFun := cf v
  map_add' := cf_add v
  map_smul' := cf_smul v

lemma cf_Fv (v v' : Fin r → Lt d) : cf v (Fv v') = if v = v' then 1 else 0 := by
  unfold cf; rw [trace_Fv]; split_ifs <;> simp

lemma sum_Fv_mul_conj (x y x' y' : Cfg d r) :
    ∑ v : Fin r → Lt d, Fv v x y * star (Fv v x' y')
      = if x = x' ∧ y = y' then (d : ℂ) ^ r else 0 := by
  simp only [Fv, tpv, star_prod]
  simp_rw [← Finset.prod_mul_distrib]
  have hp := Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset (Lt d)))
    (fun (j : Fin r) (a : Lt d) => fL a (x j) (y j) * star (fL a (x' j) (y' j)))
  rw [Fintype.piFinset_univ] at hp
  rw [← hp]
  simp only [sum_fL_mul_conj]
  split_ifs with h
  · rw [Finset.prod_eq_pow_card (b := (d : ℂ))]; · simp
    intro j _; rw [if_pos ⟨by rw [h.1], by rw [h.2]⟩]
  · have : ∃ j, ¬ (x j = x' j ∧ y j = y' j) := by
      by_contra hc; push_neg at hc
      exact h ⟨funext fun j => (hc j).1, funext fun j => (hc j).2⟩
    obtain ⟨j, hj⟩ := this
    exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)

/-- Completeness of the product basis: `Y = Σ_v cf v Y • Fv v`. -/
lemma complete (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : ∑ v, cf v Y • Fv v = Y := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cf, trace, diag_apply, Matrix.mul_apply,
    conjTranspose_apply]
  have e : ∀ v : Fin r → Lt d, ((d : ℂ) ^ r)⁻¹ * (∑ i, ∑ j, star (Fv v j i) * Y j i) * Fv v x y
      = ((d : ℂ) ^ r)⁻¹ * ∑ i, ∑ j, Y j i * (Fv v x y * star (Fv v j i)) := by
    intro v
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin r → Lt d), ← Finset.mul_sum, sum_Fv_mul_conj]
  rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
  · rw [if_pos ⟨rfl, rfl⟩]
    have hD : ((d : ℂ) ^ r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
    field_simp
  · intro j _ hj; rw [if_neg (fun h => hj h.1.symm), mul_zero]
  · simp
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun h => hi h.2.symm), mul_zero]
  · simp

lemma ext_cf {Y Y' : Matrix (Cfg d r) (Cfg d r) ℂ} (h : ∀ v, cf v Y = cf v Y') : Y = Y' := by
  rw [← complete Y, ← complete Y']; simp_rw [h]

/-- Parseval: `Σ_v |cf v Y|² = d^{-r} Tr(Y^* Y)`. -/
lemma sum_conj_cf (Y Y' : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ∑ v, conj (cf v Y) * cf v Y' = ((d : ℂ) ^ r)⁻¹ * trace (Yᴴ * Y') := by
  conv_rhs => rw [← complete Y, ← complete Y']
  rw [conjTranspose_sum, Finset.sum_mul, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_sum, trace_sum, Finset.mul_sum, Finset.sum_eq_single v]
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_Fv,
      if_pos rfl]
    simp only [smul_eq_mul, Complex.star_def]
    have hD : ((d : ℂ) ^ r) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne d))
    rw [mul_comm ((d : ℂ) ^ r)⁻¹, mul_assoc, mul_assoc, mul_inv_cancel₀ hD, mul_one]
  · intro v' _ hv'
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_Fv,
      if_neg (Ne.symm hv')]
    simp
  · simp

lemma sum_norm_cf_sq (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ∑ v, ‖cf v Y‖ ^ 2 = nrmA Y ^ 2 := by
  have h := sum_conj_cf Y Y
  have h1 : ∑ v, conj (cf v Y) * cf v Y = ((∑ v, ‖cf v Y‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun v _ => ?_; rw [Complex.conj_mul']
  rw [h1] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [h2, nrmA, Real.sq_sqrt (by
    have := trace_self_nonneg Y; positivity)]
  rw [show ((d : ℂ) ^ r)⁻¹ = ((((d : ℝ) ^ r)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul, div_eq_inv_mul]

/-! ### Words of an interval -/

/-- The letter of `wd a v` at `x`. -/
def wfun (a : ℤ) (v : Fin r → Lt d) (x : ℤ) : Lt d :=
  if h : a ≤ x ∧ x < a + r then v ⟨(x - a).toNat, by omega⟩ else 0

/-- The word with letter `v j` at `a + j` (support in `[a, a+r-1]`). -/
def wd (a : ℤ) (v : Fin r → Lt d) : Word d :=
  Finsupp.onFinset ((Finset.univ : Finset (Fin r)).image fun j : Fin r => a + (j : ℤ)) (wfun a v)
    (fun x hx => by
      unfold wfun at hx
      split_ifs at hx with h
      · exact Finset.mem_image.2 ⟨(⟨(x - a).toNat, by omega⟩ : Fin r), mem_univ _, by simp; omega⟩
      · exact absurd rfl hx)

lemma wd_apply (a : ℤ) (v : Fin r → Lt d) (x : ℤ) : wd a v x = wfun a v x := rfl

lemma wd_apply_add (a : ℤ) (v : Fin r → Lt d) (j : Fin r) : wd a v (a + j) = v j := by
  rw [wd_apply, wfun, dif_pos (by omega)]
  congr 1; ext; simp

lemma wd_apply_out (a : ℤ) (v : Fin r → Lt d) {x : ℤ} (hx : ¬ (a ≤ x ∧ x < a + r)) :
    wd a v x = 0 := by
  rw [wd_apply, wfun, dif_neg hx]

lemma wd_injective (a : ℤ) : Function.Injective (wd (d := d) (r := r) a) := by
  intro v v' h
  funext j
  rw [← wd_apply_add a v j, ← wd_apply_add a v' j, h]

lemma wd_supp (a : ℤ) (v : Fin r → Lt d) : SuppIn (Iv a r) (wd a v) := by
  intro x hx
  by_contra h
  exact (Finsupp.mem_support_iff.1 hx) (wd_apply_out a v h)

/-- The restriction of a word to `[a, a+r-1]`. -/
def rst (a : ℤ) (r : ℕ) (w : Word d) : Fin r → Lt d := fun j => w (a + j)

lemma wd_rst {a : ℤ} {w : Word d} (hw : SuppIn (Iv a r) w) : wd a (rst a r w) = w := by
  refine Finsupp.ext fun x => ?_
  by_cases hx : a ≤ x ∧ x < a + r
  · obtain ⟨j, rfl⟩ : ∃ j : Fin r, x = a + j := ⟨⟨(x - a).toNat, by omega⟩, by simp; omega⟩
    rw [wd_apply_add]; rfl
  · rw [wd_apply_out a _ hx]
    by_contra h
    exact hx (hw (Finsupp.mem_support_iff.2 (Ne.symm h)))

lemma rst_wd (a : ℤ) (v : Fin r → Lt d) : rst a r (wd a v) = v := by
  funext j; exact wd_apply_add a v j

lemma suppIn_iff_exists {a : ℤ} {w : Word d} : SuppIn (Iv a r) w ↔ ∃ v : Fin r → Lt d, w = wd a v :=
  ⟨fun h => ⟨rst a r w, (wd_rst h).symm⟩, by rintro ⟨v, rfl⟩; exact wd_supp a v⟩

/-! ### The embedding `Alg_I → ℋ` -/

/-- The embedding of `Alg_{[a, a+r-1]}` into `ℋ`. -/
def emb (a : ℤ) (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : Hs d :=
  ∑ v : Fin r → Lt d, cf v Y • ew (wd a v)

lemma emb_apply_wd (a : ℤ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) (v : Fin r → Lt d) :
    (emb a r Y : Word d → ℂ) (wd a v) = cf v Y := by
  unfold emb
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single v]
  · rw [lp.coeFn_smul, Pi.smul_apply, ew_apply, if_pos rfl, smul_eq_mul, mul_one]
  · intro v' _ hv'
    rw [lp.coeFn_smul, Pi.smul_apply, ew_apply, if_neg (fun h => hv' (wd_injective a h).symm),
      smul_zero]
  · simp

lemma emb_apply_out (a : ℤ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) {w : Word d}
    (hw : ¬ SuppIn (Iv a r) w) : (emb a r Y : Word d → ℂ) w = 0 := by
  unfold emb
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [lp.coeFn_smul, Pi.smul_apply, ew_apply, if_neg (fun h => hw (by rw [h]; exact wd_supp a v)),
    smul_zero]

lemma emb_mem (a : ℤ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : emb a r Y ∈ HL (Iv a r) :=
  fun _ hw => emb_apply_out a Y hw

lemma inner_ew_emb (a : ℤ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) (v : Fin r → Lt d) :
    ⟪ew (wd a v), emb a r Y⟫_ℂ = cf v Y := by
  rw [inner_ew_left, emb_apply_wd]

lemma emb_add (a : ℤ) (Y Y' : Matrix (Cfg d r) (Cfg d r) ℂ) :
    emb a r (Y + Y') = emb a r Y + emb a r Y' := by
  unfold emb; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_; rw [cf_add, add_smul]

lemma emb_smul (a : ℤ) (c : ℂ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    emb a r (c • Y) = c • emb a r Y := by
  unfold emb; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_; rw [cf_smul, ← smul_smul]

/-- `emb` as a linear map. -/
def embL (a : ℤ) (r : ℕ) : Matrix (Cfg d r) (Cfg d r) ℂ →ₗ[ℂ] Hs d where
  toFun := emb a r
  map_add' := emb_add a
  map_smul' := emb_smul a

lemma emb_Fv (a : ℤ) (v : Fin r → Lt d) : emb a r (Fv v) = ew (wd a v) := by
  unfold emb
  rw [Finset.sum_eq_single v]
  · rw [cf_Fv, if_pos rfl, one_smul]
  · intro v' _ hv'; rw [cf_Fv, if_neg hv', zero_smul]
  · simp

/-- The finite set of words supported in `[a, a+r-1]`. -/
def wds (a : ℤ) (r : ℕ) : Finset (Word d) := Finset.univ.image (wd (d := d) (r := r) a)

lemma mem_wds {a : ℤ} {w : Word d} : w ∈ wds a r ↔ SuppIn (Iv a r) w := by
  rw [wds, Finset.mem_image, suppIn_iff_exists]
  constructor
  · rintro ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩; exact ⟨v, mem_univ _, rfl⟩

lemma inner_emb (a : ℤ) (Y Y' : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ⟪emb a r Y, emb a r Y'⟫_ℂ = ((d : ℂ) ^ r)⁻¹ * trace (Yᴴ * Y') := by
  rw [inner_eq_sum _ _ (wds a r) (fun w hw => emb_apply_out a Y (fun h => hw (mem_wds.2 h))),
    wds, Finset.sum_image (fun v _ v' _ h => wd_injective a h)]
  simp_rw [emb_apply_wd]
  exact sum_conj_cf Y Y'

/-- `emb` is isometric for the normalized Hilbert–Schmidt norm. -/
theorem norm_emb (a : ℤ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : ‖emb a r Y‖ = nrmA Y := by
  have h : ‖emb a r Y‖ ^ 2 = nrmA Y ^ 2 := by
    rw [← sum_norm_cf_sq, @norm_sq_eq_tsum d, tsum_eq_sum (s := wds a r)]
    · rw [wds, Finset.sum_image (fun v _ v' _ h => wd_injective a h)]
      simp_rw [emb_apply_wd]
    · intro w hw; rw [emb_apply_out a Y (fun h => hw (mem_wds.2 h))]; simp
  exact (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp h

/-- The operator in `Alg_{[a,a+r-1]}` with the coefficients of `x` on the words in the interval. -/
def toMat (a : ℤ) (r : ℕ) (x : Hs d) : Matrix (Cfg d r) (Cfg d r) ℂ :=
  ∑ v : Fin r → Lt d, x (wd a v) • Fv v

lemma cf_toMat (a : ℤ) (x : Hs d) (v : Fin r → Lt d) : cf v (toMat a r x) = x (wd a v) := by
  unfold toMat
  rw [cf_sum, Finset.sum_eq_single v]
  · rw [cf_smul, cf_Fv, if_pos rfl, mul_one]
  · intro v' _ hv'; rw [cf_smul, cf_Fv, if_neg (Ne.symm hv'), mul_zero]
  · simp

lemma toMat_emb (a : ℤ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : toMat a r (emb a r Y) = Y :=
  ext_cf fun v => by rw [cf_toMat, emb_apply_wd]

lemma emb_toMat (a : ℤ) (x : Hs d) : emb a r (toMat a r x) = EL (Iv a r) x := by
  refine ext_coef fun w => ?_
  by_cases hw : SuppIn (Iv a r) w
  · obtain ⟨v, rfl⟩ := suppIn_iff_exists.1 hw
    rw [emb_apply_wd, cf_toMat]
    exact (cproj_apply_pos x hw).symm
  · rw [emb_apply_out a _ hw]; exact (cproj_apply_neg x hw).symm

lemma toMat_add (a : ℤ) (x y : Hs d) : toMat a r (x + y) = toMat a r x + toMat a r y := by
  unfold toMat; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_; rw [lp.coeFn_add, Pi.add_apply, add_smul]

lemma toMat_smul (a : ℤ) (c : ℂ) (x : Hs d) : toMat a r (c • x) = c • toMat a r x := by
  unfold toMat; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← smul_smul]

lemma emb_eq_of_mem {a : ℤ} {x : Hs d} (hx : x ∈ HL (Iv a r)) : emb a r (toMat a r x) = x := by
  rw [emb_toMat, EL_of_mem hx]

/-- The pairing of a vector with an embedded operator only sees the words of the interval. -/
lemma inner_emb_left (a : ℤ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) (x : Hs d) :
    ⟪emb a r Y, x⟫_ℂ = ⟪emb a r Y, emb a r (toMat a r x)⟫_ℂ := by
  rw [inner_eq_sum _ _ (wds a r) (fun w hw => emb_apply_out a Y (fun h => hw (mem_wds.2 h))),
    inner_eq_sum _ _ (wds a r) (fun w hw => emb_apply_out a Y (fun h => hw (mem_wds.2 h)))]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [emb_toMat, EL, cproj_apply_pos x (mem_wds.1 hw)]

/-! ### Partial traces -/

lemma ptr_Fv (j : Fin r) (v : Fin r → Lt d) :
    (siteMU j).ptr (Fv v) = if v j = 0 then Fv v else 0 := by
  obtain ⟨K, hK⟩ : ∃ K, K = tpv (Function.update (fun i => fL (v i)) j 1) := ⟨_, rfl⟩
  have e : Fv v = loc j (fL (v j)) * K := by
    rw [hK]; unfold Fv; rw [loc_mul_tpv]; refine congrArg tpv (funext fun i => ?_)
    by_cases h : i = j
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hc : (siteMU j).Comm K := by
    intro a b
    have := comm_tpv (Y := (siteMU j).E a b) (univ.erase j) (fun k hk => by
        rw [siteMU_E]; exact comm_loc_of_ne (Ne.symm (ne_of_mem_erase hk)) _)
      (Function.update (fun i => fL (v i)) j 1) (fun i hi => by
        have : i = j := by by_contra h; exact hi (mem_erase.2 ⟨h, mem_univ _⟩)
        subst this; simp)
    rw [hK]; exact this.symm
  rw [e, (siteMU j).ptr_mul_right hc, ptr_loc_self]
  split_ifs with h
  · rw [h, fL_zero, loc_one, trace_one, Fintype.card_fin,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d)), one_smul]
  · rw [trace_fL_of_ne h, mul_zero, zero_smul, Matrix.zero_mul]

lemma cf_ptr (j : Fin r) (v : Fin r → Lt d) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    cf v ((siteMU j).ptr Y) = if v j = 0 then cf v Y else 0 := by
  unfold cf
  rw [(siteMU j).trace_conjTranspose_ptr (siteMU_star j), ptr_Fv]
  split_ifs <;> simp

lemma suppIn_ne_iff (a : ℤ) (v : Fin r → Lt d) (j : Fin r) :
    SuppIn {x | x ≠ a + j} (wd a v) ↔ v j = 0 := by
  constructor
  · intro h; by_contra hv
    have : a + (j : ℤ) ∈ (wd a v).support := by
      rw [Finsupp.mem_support_iff, wd_apply_add]; exact hv
    exact h this rfl
  · intro hv x hx hxe
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hxe, wd_apply_add] at hx
    exact hx hv

/-- On embedded operators the conditional expectation `E_{ℤ∖{a+j}}` is the normalized partial
trace over site `j` (sec:setting). -/
theorem emb_ptr (a : ℤ) (j : Fin r) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    emb a r ((siteMU j).ptr Y) = EL {x | x ≠ a + j} (emb a r Y) := by
  refine ext_coef fun w => ?_
  by_cases hw : SuppIn (Iv a r) w
  · obtain ⟨v, rfl⟩ := suppIn_iff_exists.1 hw
    rw [emb_apply_wd, cf_ptr]
    by_cases hv : v j = 0
    · rw [if_pos hv, EL, cproj_apply_pos _ ((suppIn_ne_iff a v j).2 hv), emb_apply_wd]
    · rw [if_neg hv, EL, cproj_apply_neg _ (fun h => hv ((suppIn_ne_iff a v j).1 h))]
  · rw [emb_apply_out a _ hw]
    by_cases h2 : SuppIn {x | x ≠ a + j} w
    · rw [EL, cproj_apply_pos _ h2, emb_apply_out a _ hw]
    · rw [EL, cproj_apply_neg _ h2]

end Kpz.Setting
