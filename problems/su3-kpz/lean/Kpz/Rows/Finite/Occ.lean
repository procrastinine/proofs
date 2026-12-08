import Kpz.Rows.Finite.AuxAlg
import Kpz.Lax.Gauss
import Kpz.CurrentBound.Create
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Order.Antidiag.Pi

/-!
# The norm of the highest weight vectors `G_1d^m` (proof of lem:sector-chain(iii))

In the occupation basis of `Aux_t = Sym^t ℂ^d`,
`‖G_1d^m‖_HS^2 = Σ_n (n_1+m)!/n_1! · n_d!/(n_d-m)! = (m!)^2 C(t+m+d-1, 2m+d-1)` (`hn_hw_sq`).

`Aux_t` is the symmetric subspace of `(ℂ^d)^{⊗t}` with an abstract orthonormal basis (`symBasis`);
the occupation basis enters through the orbit-averaging projection `Qm = J J^*` (`JJ_eq_Q`) and
the orbit indicators `ind n`, on which `G_ab` acts by `G_ab ind_n = (n_a + 1) ind_{n + e_a - e_b}`
(`Gfull_ind`). The sum over occupation vectors is evaluated with generating functions
(`sum_piAntidiag_prod_coeff`, `PowerSeries.invOneSubPow`), as in the manuscript.
-/

noncomputable section

open Finset Matrix Kpz.Lax

namespace Kpz.Rows.Finite

open Kpz.CurrentBound

variable {d t : ℕ}

/-! ### Occupation numbers of words -/

lemma occ_eq_sum (w : Cfg d t) (x : Fin d) : occ w x = ∑ i, if w i = x then 1 else 0 := by
  unfold occ; rw [card_filter]

/-- Changing one letter: `occ (w[i ↦ b]) x + [w_i = x] = occ w x + [b = x]`. -/
lemma occ_update (w : Cfg d t) (i : Fin t) (b x : Fin d) :
    occ (Function.update w i b) x + (if w i = x then 1 else 0)
      = occ w x + (if b = x then 1 else 0) := by
  rw [occ_eq_sum, occ_eq_sum, ← Finset.add_sum_erase _ _ (mem_univ i),
    ← Finset.add_sum_erase _ _ (mem_univ i)]
  have : ∑ k ∈ univ.erase i, (if Function.update w i b k = x then 1 else 0)
      = ∑ k ∈ univ.erase i, (if w k = x then 1 else 0) :=
    sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  rw [this, Function.update_self]; ring

lemma sum_occ (w : Cfg d t) : ∑ x, occ w x = t := by
  unfold occ
  rw [← card_eq_sum_card_fiberwise (f := w) (t := univ) (fun _ _ => mem_univ _)]
  simp

lemma occ_cons (x : Fin d) (w : Cfg d t) (y : Fin d) :
    occ (Fin.cons x w : Cfg d (t + 1)) y = occ w y + if x = y then 1 else 0 := by
  rw [occ_eq_sum, occ_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]; ring

lemma exists_occ : ∀ (t : ℕ) (n : Fin d → ℕ), ∑ x, n x = t → ∃ w : Cfg d t, occ w = n
  | 0, n, h => by
    refine ⟨Fin.elim0, ?_⟩
    funext x
    have := (sum_eq_zero_iff.mp h) x (mem_univ x)
    rw [this, occ_eq_sum]; simp
  | t + 1, n, h => by
    obtain ⟨x, hx⟩ : ∃ x, n x ≠ 0 := by
      by_contra hc; push_neg at hc; simp [hc] at h
    set n' := Function.update n x (n x - 1) with hn'
    have hrel : ∀ y, n y = n' y + if x = y then 1 else 0 := by
      intro y
      by_cases hy : y = x
      · subst hy; simp [hn']; omega
      · simp [hn', hy, Ne.symm hy]
    have hs : ∑ y, n' y = t := by
      have : ∑ y, n y = ∑ y, n' y + 1 := by
        simp_rw [hrel]; rw [sum_add_distrib]; simp
      omega
    obtain ⟨w, hw⟩ := exists_occ t n' hs
    exact ⟨Fin.cons x w, by funext y; rw [occ_cons, hw, hrel]⟩

lemma image_occ : (univ : Finset (Cfg d t)).image occ = piAntidiag univ t := by
  ext n
  simp only [mem_image, mem_univ, true_and, mem_piAntidiag]
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨sum_occ w, fun _ _ => trivial⟩
  · rintro ⟨h, -⟩; exact exists_occ t n h

/-- Symmetric vectors are constant on orbits. -/
lemma sym_const {v : EuclideanSpace ℂ (Cfg d t)} (hv : v ∈ symSub d t) {w w' : Cfg d t}
    (h : occ w = occ w') : v w = v w' := by
  have hc := card_perm_eq w w'
  rw [if_pos h] at hc
  have hpos : 0 < Fintype.card {σ : Equiv.Perm (Fin t) // w ∘ σ = w'} := by
    rw [hc]; exact prod_pos fun x _ => Nat.factorial_pos _
  obtain ⟨⟨σ, hσ⟩⟩ := Fintype.card_pos_iff.mp hpos
  rw [← hσ]; exact (hv σ w).symm

/-! ### The orbit-averaging projection -/

/-- The orbit of `n`. -/
def orb (n : Fin d → ℕ) : Finset (Cfg d t) := univ.filter fun u => occ u = n

/-- `Q_{ww'} = [occ w = occ w'] / |orbit|`. -/
def Qm (d t : ℕ) : Matrix (Cfg d t) (Cfg d t) ℂ :=
  fun w w' => if occ w = occ w' then (((orb (t := t) (occ w)).card : ℕ) : ℂ)⁻¹ else 0

lemma orb_card_pos (w : Cfg d t) : 0 < (orb (t := t) (occ w)).card :=
  card_pos.mpr ⟨w, by simp [orb]⟩

lemma conjJ_Q : (symJ d t)ᴴ * Qm d t = (symJ d t)ᴴ := by
  ext k w'
  simp only [Matrix.mul_apply, conjTranspose_apply, Qm]
  have hcol : ∀ w, occ w = occ w' → symJ d t w k = symJ d t w' k := fun w h =>
    sym_const (v := (symBasis d t k : EuclideanSpace ℂ (Cfg d t))) (symBasis d t k).2 h
  have : ∀ w, star (symJ d t w k)
      * (if occ w = occ w' then (((orb (t := t) (occ w)).card : ℕ) : ℂ)⁻¹ else 0)
      = if w ∈ orb (t := t) (occ w') then star (symJ d t w' k)
          * (((orb (t := t) (occ w')).card : ℕ) : ℂ)⁻¹ else 0 := by
    intro w
    by_cases h : occ w = occ w'
    · rw [if_pos h, if_pos (by simp [orb, h]), hcol w h, h]
    · rw [if_neg h, if_neg (by simp [orb, h]), mul_zero]
  simp_rw [this]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have hc : (((orb (t := t) (occ w')).card : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (orb_card_pos w').ne'
  field_simp

lemma Q_col_mem (w' : Cfg d t) :
    WithLp.toLp 2 (fun w => Qm d t w w') ∈ symSub d t := by
  intro σ w
  show Qm d t (w ∘ σ) w' = Qm d t w w'
  simp only [Qm, cnt_comp]

lemma JJ_eq_Q : symJ d t * (symJ d t)ᴴ = Qm d t := by
  have h1 : symJ d t * (symJ d t)ᴴ * Qm d t = Qm d t := by
    ext w w'
    have := symJ_mulVec_conj (Q_col_mem (d := d) (t := t) w')
    have e := congrFun this w
    rw [mulVec_mulVec] at e
    simpa only [Matrix.mul_apply, mulVec, dotProduct, WithLp.ofLp_toLp] using e
  calc symJ d t * (symJ d t)ᴴ = symJ d t * ((symJ d t)ᴴ * Qm d t) := by rw [conjJ_Q]
    _ = Qm d t := by rw [← Matrix.mul_assoc, h1]

/-! ### `G_ab` on orbit indicators -/

/-- The indicator of the orbit `n`. -/
def ind (n : Fin d → ℕ) : Cfg d t → ℂ := fun w => if occ w = n then 1 else 0

/-- `n + e_a - e_b`. -/
def sh (a b : Fin d) (n : Fin d → ℕ) : Fin d → ℕ :=
  fun x => if x = a then n x + 1 else if x = b then n x - 1 else n x

/-- `n + m e_a - m e_b`. -/
def shm (a b : Fin d) (m : ℕ) (n : Fin d → ℕ) : Fin d → ℕ :=
  fun x => if x = a then n x + m else if x = b then n x - m else n x

lemma Gfull_mulVec (a b : Fin d) (v : Cfg d t → ℂ) (w : Cfg d t) :
    (Gfull d t a b).mulVec v w = ∑ i, if w i = a then v (Function.update w i b) else 0 := by
  simp only [Gfull, sum_mulVec', Finset.sum_apply, eu_loc_mulVec]

lemma occ_update_iff {a b : Fin d} (hab : a ≠ b) (n : Fin d → ℕ) {w : Cfg d t} {i : Fin t}
    (hi : w i = a) : occ (Function.update w i b) = n ↔ (1 ≤ n b ∧ occ w = sh a b n) := by
  have hu : ∀ x, occ (Function.update w i b) x + (if a = x then 1 else 0)
      = occ w x + (if b = x then 1 else 0) := by
    intro x; have := occ_update w i b x; rwa [hi] at this
  have hba : ¬ b = a := Ne.symm hab
  constructor
  · intro h
    have hA := hu a; have hB := hu b
    rw [h] at hA hB
    simp only [if_true, if_neg hab, if_neg hba] at hA hB
    refine ⟨by omega, ?_⟩
    funext x
    simp only [sh]
    by_cases hxa : x = a
    · rw [if_pos hxa, hxa]; omega
    · by_cases hxb : x = b
      · rw [if_neg hxa, if_pos hxb, hxb]; omega
      · rw [if_neg hxa, if_neg hxb]
        have hX := hu x
        rw [h, if_neg (Ne.symm hxa), if_neg (Ne.symm hxb)] at hX; omega
  · rintro ⟨hb, h⟩
    funext x
    have hX := hu x
    rw [h] at hX
    simp only [sh] at hX
    by_cases hxa : x = a
    · rw [if_pos hxa, if_pos hxa.symm, hxa, if_neg hba] at hX; rw [hxa]; omega
    · by_cases hxb : x = b
      · rw [if_neg hxa, if_pos hxb, if_neg (Ne.symm hxa), if_pos hxb.symm] at hX; rw [hxb] at hX ⊢
        omega
      · rw [if_neg hxa, if_neg hxb, if_neg (Ne.symm hxa), if_neg (Ne.symm hxb)] at hX; omega

/-- `G_ab ind_n = (n_a + 1) ind_{n + e_a - e_b}` (and `0` if `n_b = 0`). -/
lemma Gfull_ind {a b : Fin d} (hab : a ≠ b) (n : Fin d → ℕ) :
    (Gfull d t a b).mulVec (ind n)
      = if 1 ≤ n b then (((n a + 1 : ℕ) : ℂ)) • ind (sh a b n) else 0 := by
  funext w
  rw [Gfull_mulVec]
  have hterm : ∀ i, (if w i = a then ind (t := t) n (Function.update w i b) else 0)
      = if w i = a then (if 1 ≤ n b ∧ occ w = sh a b n then (1 : ℂ) else 0) else 0 := by
    intro i
    by_cases hi : w i = a
    · rw [if_pos hi, if_pos hi]; simp only [ind]; rw [if_congr (occ_update_iff hab n hi) rfl rfl]
    · rw [if_neg hi, if_neg hi]
  simp_rw [hterm]
  by_cases hb : 1 ≤ n b
  · rw [if_pos hb]
    simp only [Pi.smul_apply, ind, smul_eq_mul]
    by_cases hw : occ w = sh a b n
    · have hc : (if 1 ≤ n b ∧ occ w = sh a b n then (1 : ℂ) else 0) = 1 := if_pos ⟨hb, hw⟩
      simp only [hc, if_pos hw, mul_one]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : (univ.filter fun i => w i = a).card = occ w a := rfl
      rw [this, hw]; simp [sh]
    · have hc : (if 1 ≤ n b ∧ occ w = sh a b n then (1 : ℂ) else 0) = 0 :=
        if_neg (fun h => hw h.2)
      simp only [hc, if_neg hw, mul_zero]; simp
  · rw [if_neg hb]
    have hc : (if 1 ≤ n b ∧ occ w = sh a b n then (1 : ℂ) else 0) = 0 := if_neg (fun h => hb h.1)
    simp only [hc]; simp

lemma sh_shm (a b : Fin d) (m : ℕ) (n : Fin d → ℕ) :
    sh a b (shm a b m n) = shm a b (m + 1) n := by
  funext x; simp only [sh, shm]
  by_cases hxa : x = a
  · simp only [if_pos hxa]; omega
  · by_cases hxb : x = b
    · simp only [if_neg hxa, if_pos hxb]; omega
    · simp only [if_neg hxa, if_neg hxb]

lemma shm_zero (a b : Fin d) (n : Fin d → ℕ) : shm a b 0 n = n := by
  funext x; simp only [shm]; split_ifs <;> simp

/-- `G_ab^m ind_n = Π_{k<m} (n_a + 1 + k) ind_{n + m e_a - m e_b}` for `m ≤ n_b`, else `0`. -/
lemma Gpow_ind {a b : Fin d} (hab : a ≠ b) (m : ℕ) (n : Fin d → ℕ) :
    (Gfull d t a b ^ m).mulVec (ind n)
      = if m ≤ n b then (((∏ k ∈ range m, (n a + 1 + k) : ℕ) : ℂ)) • ind (shm a b m n) else 0 := by
  induction m with
  | zero => simp [shm_zero]
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]
    have hb' : (shm a b m n) b = n b - m := by simp [shm, Ne.symm hab]
    have ha' : (shm a b m n) a = n a + m := by simp [shm]
    by_cases h : m + 1 ≤ n b
    · rw [if_pos (by omega), if_pos h, mulVec_smul, Gfull_ind hab, if_pos (by rw [hb']; omega),
        smul_smul, sh_shm, ha', prod_range_succ]
      push_cast; ring_nf
    · rw [if_neg h]
      by_cases h' : m ≤ n b
      · rw [if_pos h', mulVec_smul, Gfull_ind hab, if_neg (by rw [hb']; omega), smul_zero]
      · rw [if_neg h', mulVec_zero]

lemma shm_shm {a b : Fin d} (hab : a ≠ b) {m : ℕ} {n : Fin d → ℕ} (hm : m ≤ n b) :
    shm b a m (shm a b m n) = n := by
  funext x; simp only [shm]
  by_cases hxa : x = a
  · subst hxa; simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [Ne.symm hab]; omega
    · simp [hxa, hxb]

/-- `Π_{k<m} (x + 1 + k) = m! C(x+m, m)`. -/
lemma prod_asc (x m : ℕ) : ∏ k ∈ range m, (x + 1 + k) = m.factorial * (x + m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ]
    have h := Nat.add_one_mul_choose_eq (x + m) m
    rw [show x + (m + 1) = x + m + 1 by ring]
    have : (x + m + 1) * (x + m).choose m = (x + m + 1).choose (m + 1) * (m + 1) := h
    calc m.factorial * (x + m).choose m * (x + 1 + m)
        = m.factorial * ((x + m + 1) * (x + m).choose m) := by ring
      _ = _ := by rw [this]; ring

/-- `G_ba^m G_ab^m ind_n = m!^2 C(n_a+m, m) C(n_b, m) ind_n`. -/
lemma GG_ind {a b : Fin d} (hab : a ≠ b) (m : ℕ) (n : Fin d → ℕ) :
    (Gfull d t b a ^ m * Gfull d t a b ^ m).mulVec (ind n)
      = (((m.factorial ^ 2 * (n a + m).choose m * (n b).choose m : ℕ) : ℂ)) • ind n := by
  rw [← mulVec_mulVec, Gpow_ind hab]
  split_ifs with h
  · rw [mulVec_smul, Gpow_ind (Ne.symm hab), if_pos (by simp [shm]), shm_shm hab h, smul_smul]
    congr 1
    have hb : (shm a b m n) b = n b - m := by simp [shm, Ne.symm hab]
    rw [hb, prod_asc, prod_asc, Nat.sub_add_cancel h]
    push_cast; ring
  · rw [mulVec_zero, Nat.choose_eq_zero_of_lt (show n b < m by omega)]; simp

/-! ### The trace -/

lemma Gpow_mem (a b : Fin d) (m : ℕ) {v : EuclideanSpace ℂ (Cfg d t)} (hv : v ∈ symSub d t) :
    WithLp.toLp 2 ((Gfull d t a b ^ m).mulVec v) ∈ symSub d t := by
  induction m generalizing v with
  | zero => simpa using hv
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact Gfull_mem (ih hv) a b

lemma symG_pow (a b : Fin d) (m : ℕ) :
    symG (s := t) a b ^ m = (symJ d t)ᴴ * (Gfull d t a b ^ m) * symJ d t := by
  induction m with
  | zero => simp [symJ_conj_mul]
  | succ m ih =>
    rw [pow_succ, ih, symG]
    calc (symJ d t)ᴴ * Gfull d t a b ^ m * symJ d t * ((symJ d t)ᴴ * Gfull d t a b * symJ d t)
        = (symJ d t)ᴴ * Gfull d t a b ^ m
          * (symJ d t * ((symJ d t)ᴴ * (Gfull d t a b * symJ d t))) := by
          simp only [Matrix.mul_assoc]
      _ = (symJ d t)ᴴ * Gfull d t a b ^ m * (Gfull d t a b * symJ d t) := by
          rw [symJ_fix _ (fun v hv => Gfull_mem hv a b)]
      _ = _ := by rw [pow_succ]; simp only [Matrix.mul_assoc]

/-- `‖J^* T J‖_HS^2 = Re Tr(T^*T J J^*)` for `T` preserving `Sym^t`. -/
lemma hn_conj_sq (T : Matrix (Cfg d t) (Cfg d t) ℂ)
    (hT : ∀ v ∈ symSub d t, WithLp.toLp 2 (T.mulVec v) ∈ symSub d t) :
    hn ((symJ d t)ᴴ * T * symJ d t) ^ 2 = (trace (Tᴴ * T * Qm d t)).re := by
  rw [hn_sq, ← JJ_eq_Q]
  congr 1
  have e : ((symJ d t)ᴴ * T * symJ d t)ᴴ * ((symJ d t)ᴴ * T * symJ d t)
      = (symJ d t)ᴴ * Tᴴ * (symJ d t * ((symJ d t)ᴴ * (T * symJ d t))) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, symJ_fix T hT, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-! ### Sums over occupation vectors -/

lemma sum_piAntidiag_prod_coeff {ι : Type*} [DecidableEq ι] (F : ι → PowerSeries ℤ) (s : Finset ι)
    (n : ℕ) : ∑ f ∈ piAntidiag s n, ∏ i ∈ s, PowerSeries.coeff (R := ℤ) (f i) (F i)
      = PowerSeries.coeff (R := ℤ) n (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction generalizing n with
  | empty =>
    rw [piAntidiag_empty, prod_empty, PowerSeries.coeff_one]
    split_ifs <;> simp
  | cons i s hi ih =>
    rw [piAntidiag_cons hi, sum_disjiUnion, prod_cons, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_map, ← ih, mul_sum]
    refine sum_congr rfl fun f hf => ?_
    have hfi : f i = 0 := by
      by_contra h; exact hi ((mem_piAntidiag.mp hf).2 i h)
    rw [prod_cons]
    simp only [addRightEmbedding_apply, Pi.add_apply, if_true, hfi, zero_add]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have : j ≠ i := fun h => hi (h ▸ hj)
    simp [this]

/-- The unit `(1 - X)^{-1}`. -/
def uInv : (PowerSeries ℤ)ˣ :=
  (Units.mkOfMulEqOne (1 - PowerSeries.X) (PowerSeries.mk 1 : PowerSeries ℤ) <|
    Eq.trans (mul_comm _ _) (PowerSeries.mk_one_mul_one_sub_eq_one ℤ))⁻¹

lemma uInv_pow (k : ℕ) : (uInv ^ k : (PowerSeries ℤ)ˣ) = PowerSeries.invOneSubPow ℤ k := by
  rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow]; rfl

lemma coeff_uInv_pow (k j : ℕ) :
    PowerSeries.coeff (R := ℤ) j ((uInv ^ (k + 1) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = (k + j).choose k := by
  rw [uInv_pow, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]

lemma coeff_uInv_pow' (k j : ℕ) :
    PowerSeries.coeff (R := ℤ) j ((uInv : PowerSeries ℤ) ^ (k + 1)) = (k + j).choose k := by
  rw [← Units.val_pow_eq_pow_val]; exact coeff_uInv_pow k j

lemma coeff_uInv (j : ℕ) : PowerSeries.coeff (R := ℤ) j (uInv : PowerSeries ℤ) = 1 := by
  have := coeff_uInv_pow' 0 j; simpa using this

/-- **The occupation sum**: `Σ_{|n| = t} C(n_a + m, m) C(n_b, m) = C(t+m+d-1, 2m+d-1)`. -/
lemma occ_sum {a b : Fin d} (hab : a ≠ b) (m : ℕ) (hm : m ≤ t) :
    ∑ n ∈ piAntidiag (univ : Finset (Fin d)) t, (n a + m).choose m * (n b).choose m
      = (t + m + d - 1).choose (2 * m + d - 1) := by
  classical
  let α : Fin d → ℕ := fun x => if x = a then m else if x = b then m else 0
  let F : Fin d → PowerSeries ℤ := fun x =>
    PowerSeries.X ^ (if x = b then m else 0) * ((uInv ^ (α x + 1) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  have hcoef : ∀ n : Fin d → ℕ, ∏ x, PowerSeries.coeff (R := ℤ) (n x) (F x)
      = (((n a + m).choose m * (n b).choose m : ℕ) : ℤ) := by
    intro n
    have hx : ∀ x, PowerSeries.coeff (R := ℤ) (n x) (F x)
        = (if x = a then (((n a + m).choose m : ℕ) : ℤ) else 1)
          * (if x = b then (((n b).choose m : ℕ) : ℤ) else 1) := by
      intro x
      simp only [F, α, PowerSeries.coeff_X_pow_mul']
      by_cases hxa : x = a
      · subst hxa; simp [hab, coeff_uInv_pow', add_comm]
      · by_cases hxb : x = b
        · subst hxb
          simp only [hxa, if_true, if_false, coeff_uInv_pow, one_mul]
          split_ifs with h
          · rw [Nat.add_sub_cancel' h]
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · simp [hxa, hxb, coeff_uInv]
    simp_rw [hx]
    rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    simp
  have hprod : ∏ x, F x = PowerSeries.X ^ m
      * ((uInv ^ (2 * m + d) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
    simp only [F]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← Units.coe_prod, prod_pow_eq_pow_sum]
    congr 2
    · rw [sum_ite_eq']; simp
    · simp only [α]
      rw [sum_add_distrib]
      have : ∑ x : Fin d, (if x = a then m else if x = b then m else 0) = 2 * m := by
        have e : ∀ x : Fin d, (if x = a then m else if x = b then m else 0)
            = (if x = a then m else 0) + (if x = b then m else 0) := by
          intro x; by_cases hxa : x = a
          · subst hxa; simp [hab]
          · simp [hxa]
        simp_rw [e]; rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']; simp; ring
      rw [this]; simp
  have h := sum_piAntidiag_prod_coeff F univ t
  simp_rw [hcoef] at h
  rw [hprod, PowerSeries.coeff_X_pow_mul', if_pos hm] at h
  have h2 : 2 * m + d = (2 * m + d - 1) + 1 := by
    have : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; exact absurd a.isLt (by omega)
      · exact hd
    omega
  rw [h2, coeff_uInv_pow] at h
  have h3 : 2 * m + d - 1 + (t - m) = t + m + d - 1 := by
    have : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; exact absurd a.isLt (by omega)
      · exact hd
    omega
  rw [h3] at h
  exact_mod_cast h

/-- **`‖G_ab^m‖_HS^2 = (m!)^2 C(t+m+d-1, 2m+d-1)`** on `Sym^t ℂ^d` (`a ≠ b`, `m ≤ t`). -/
theorem hn_symG_pow_sq {a b : Fin d} (hab : a ≠ b) (m : ℕ) (hm : m ≤ t) :
    hn (symG (s := t) a b ^ m) ^ 2
      = ((m.factorial : ℝ)) ^ 2 * (((t + m + d - 1).choose (2 * m + d - 1) : ℕ) : ℝ) := by
  rw [symG_pow, hn_conj_sq _ (fun v hv => Gpow_mem a b m hv)]
  have hstar : (Gfull d t a b ^ m)ᴴ = Gfull d t b a ^ m := by
    rw [conjTranspose_pow, Gfull_star]
  rw [hstar]
  set N := Gfull d t b a ^ m * Gfull d t a b ^ m with hN
  -- `Tr(N Q) = Σ_w f(occ w) / |orbit|`
  have hdiag : ∀ w, (N * Qm d t) w w = (((m.factorial ^ 2 * (occ w a + m).choose m
      * (occ w b).choose m : ℕ) : ℂ)) * (((orb (t := t) (occ w)).card : ℕ) : ℂ)⁻¹ := by
    intro w
    have e := congrFun (GG_ind (t := t) hab m (occ w)) w
    simp only [mulVec, dotProduct, Pi.smul_apply, ind, smul_eq_mul, if_true, mul_one] at e
    rw [Matrix.mul_apply]
    have hx : ∀ x, N w x * Qm d t x w
        = (N w x * if occ x = occ w then 1 else 0) * (((orb (t := t) (occ w)).card : ℕ) : ℂ)⁻¹ := by
      intro x; simp only [Qm]
      by_cases h : occ x = occ w
      · rw [if_pos h, if_pos h, mul_one, h]
      · rw [if_neg h, if_neg h]; simp
    simp_rw [hx]; rw [← sum_mul, e]
  have htr : trace (N * Qm d t) = ∑ w : Cfg d t, (((m.factorial ^ 2 * (occ w a + m).choose m
      * (occ w b).choose m : ℕ) : ℂ)) * (((orb (t := t) (occ w)).card : ℕ) : ℂ)⁻¹ := by
    simp only [trace, diag_apply]; exact sum_congr rfl fun w _ => hdiag w
  rw [htr]
  have hc : ∀ n ∈ (univ : Finset (Cfg d t)).image occ,
      (univ.filter fun w : Cfg d t => occ w = n).card • ((((m.factorial ^ 2 * (n a + m).choose m
        * (n b).choose m : ℕ) : ℂ)) * (((orb (t := t) n).card : ℕ) : ℂ)⁻¹)
      = (((m.factorial ^ 2 * (n a + m).choose m * (n b).choose m : ℕ) : ℂ)) := by
    intro n hn
    obtain ⟨w, -, rfl⟩ := mem_image.mp hn
    have hpos := orb_card_pos (t := t) w
    rw [nsmul_eq_mul, show (univ.filter fun w' : Cfg d t => occ w' = occ w) = orb (occ w) from rfl]
    have : (((orb (t := t) (occ w)).card : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  have hF := Finset.sum_comp (s := (univ : Finset (Cfg d t)))
    (fun n : Fin d → ℕ => (((m.factorial ^ 2 * (n a + m).choose m * (n b).choose m : ℕ) : ℂ))
      * (((orb (t := t) n).card : ℕ) : ℂ)⁻¹) occ
  rw [hF, sum_congr rfl hc, image_occ, ← Nat.cast_sum]
  have hs : ∑ n ∈ piAntidiag (univ : Finset (Fin d)) t,
      m.factorial ^ 2 * (n a + m).choose m * (n b).choose m
      = m.factorial ^ 2 * (t + m + d - 1).choose (2 * m + d - 1) := by
    rw [← occ_sum hab m hm, mul_sum]; simp_rw [mul_assoc]
  rw [hs, Complex.natCast_re]; push_cast; ring

end Kpz.Rows.Finite
