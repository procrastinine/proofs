import Kpz.Setting.SwapDefinition
import Kpz.Fibre.ChargeWave

/-!
# The reflection symmetry (proof of lem:symmetries)

`Rf` is the unitary of `ℋ` induced by the reflection `x ↦ -x` of the chain (the automorphism
`ϱ` of the manuscript).  In a symmetric frame `[-M, M]` it is the reindexing `rv` of matrices
by `Fin.rev`, which fixes `H_Λ` (`rv_HI`); hence `Rf` commutes with `K` on local vectors
(`Kfun_Rf`) and with the dynamics (`Rf_U`).  `Rf_qv`: `ϱ(q_x) = q_{-x}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Finset Filter Topology Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

variable {d : ℕ} [NeZero d]

/-! ### Reflection of words -/

/-- The reflected word `x ↦ w(-x)`. -/
def rhoW (w : Word d) : Word d := Finsupp.equivMapDomain (Equiv.neg ℤ) w

lemma rhoW_apply (w : Word d) (x : ℤ) : rhoW w x = w (-x) := by
  rw [rhoW, Finsupp.equivMapDomain_apply]; rfl

lemma rhoW_rhoW (w : Word d) : rhoW (rhoW w) = w := by
  ext x : 1
  rw [rhoW_apply, rhoW_apply, neg_neg]

/-- Reflection as an equivalence of words. -/
def rhoE : Word d ≃ Word d := ⟨rhoW, rhoW, rhoW_rhoW, rhoW_rhoW⟩

/-- **The reflection** `ϱ` on `ℋ`. -/
def Rf : Hs d ≃ₗᵢ[ℂ] Hs d := reix rhoE

lemma Rf_apply (v : Hs d) (w : Word d) : (Rf v : Word d → ℂ) w = v (rhoW w) := rfl

lemma Rf_Rf (v : Hs d) : Rf (Rf v) = v :=
  ext_coef fun w => by rw [Rf_apply, Rf_apply, rhoW_rhoW]

lemma inner_Rf_left (v w : Hs d) : ⟪Rf v, w⟫_ℂ = ⟪v, Rf w⟫_ℂ := by
  have := (Rf (d := d)).inner_map_map v (Rf w)
  rw [Rf_Rf] at this; exact this

/-! ### Reflection of matrices -/

/-- Reversal of configurations. -/
def revC (L : ℕ) : Cfg d L ≃ Cfg d L where
  toFun c := c ∘ Fin.rev
  invFun c := c ∘ Fin.rev
  left_inv c := by funext j; simp
  right_inv c := by funext j; simp

/-- The reflected matrix. -/
def rv {L : ℕ} (Y : Matrix (Cfg d L) (Cfg d L) ℂ) : Matrix (Cfg d L) (Cfg d L) ℂ :=
  Y.submatrix (revC L) (revC L)

variable {L : ℕ}

lemma rv_apply (Y : Matrix (Cfg d L) (Cfg d L) ℂ) (c c' : Cfg d L) :
    rv Y c c' = Y (c ∘ Fin.rev) (c' ∘ Fin.rev) := rfl

lemma rv_mul (A B : Matrix (Cfg d L) (Cfg d L) ℂ) : rv (A * B) = rv A * rv B :=
  (Matrix.submatrix_mul_equiv A B _ (revC L) _).symm

lemma rv_sub (A B : Matrix (Cfg d L) (Cfg d L) ℂ) : rv (A - B) = rv A - rv B := rfl

lemma rv_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Cfg d L) (Cfg d L) ℂ) :
    rv (∑ i ∈ s, f i) = ∑ i ∈ s, rv (f i) := by
  ext c c'; simp only [rv_apply, Matrix.sum_apply]

lemma rv_conjTranspose (A : Matrix (Cfg d L) (Cfg d L) ℂ) : rv Aᴴ = (rv A)ᴴ := rfl

lemma trace_rv (A : Matrix (Cfg d L) (Cfg d L) ℂ) : trace (rv A) = trace A := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, rv_apply]
  exact Equiv.sum_comp (revC L) (fun c => A c c)

lemma rv_loc (j : Fin L) (o : Matrix (Fin d) (Fin d) ℂ) : rv (loc j o) = loc (Fin.rev j) o := by
  ext c c'
  rw [rv_apply, loc_apply, loc_apply]
  have key : (c' ∘ Fin.rev = Function.update (c ∘ Fin.rev) j ((c' ∘ Fin.rev) j))
      ↔ (c' = Function.update c (Fin.rev j) (c' (Fin.rev j))) := by
    constructor
    · intro h; funext i
      have h1 := congrFun h (Fin.rev i)
      simp only [Function.comp_apply, Fin.rev_rev, Function.update_apply] at h1 ⊢
      rw [h1]
      by_cases hi : i = Fin.rev j
      · subst hi; simp
      · have : Fin.rev i ≠ j := fun h' => hi (by rw [← h', Fin.rev_rev])
        simp [hi, this]
    · intro h; funext i
      have h1 := congrFun h (Fin.rev i)
      simp only [Function.comp_apply, Function.update_apply] at h1 ⊢
      rw [h1]
      by_cases hi : i = j
      · subst hi; simp
      · have : Fin.rev i ≠ Fin.rev j := fun h' => hi (Fin.rev_injective h')
        simp [hi, this]
  by_cases h : c' = Function.update c (Fin.rev j) (c' (Fin.rev j))
  · rw [if_pos h, if_pos (key.2 h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h (key.1 h'))]

lemma rv_Psw (i j : Fin L) : rv (Psw (d := d) i j) = Psw (Fin.rev i) (Fin.rev j) := by
  unfold Psw Kpz.Lax.swap
  simp only [rv_sum, rv_mul, siteMU_E, rv_loc]

lemma Psw_symm {i j : Fin L} (hij : i ≠ j) : Psw (d := d) i j = Psw j i := by
  unfold Psw Kpz.Lax.swap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [siteMU_E]
  exact loc_comm hij _ _

/-- The Hamiltonian of an interval is reflection invariant. -/
lemma rv_HI (L : ℕ) : rv (Kpz.Rows.Finite.HI d L) = Kpz.Rows.Finite.HI d L := by
  set g : ℕ → Matrix (Cfg d L) (Cfg d L) ℂ := fun i =>
    if h : i + 1 < L then Psw ⟨i, by omega⟩ ⟨i + 1, h⟩ else 0 with hg
  have hHI : Kpz.Rows.Finite.HI d L = ∑ i ∈ Finset.range (L - 1), g i := by
    unfold Kpz.Rows.Finite.HI
    have h1 : (∑ x : Fin L, if h : x.val + 1 < L then Psw x ⟨x.val + 1, h⟩ else 0)
        = ∑ x : Fin L, g x := rfl
    rw [h1, Fin.sum_univ_eq_sum_range g L]
    exact (Finset.sum_subset (Finset.range_mono (Nat.sub_le L 1)) (fun i hi hni => by
      rw [Finset.mem_range] at hi hni
      exact dif_neg (by omega))).symm
  have hg' : ∀ i ∈ Finset.range (L - 1), rv (g i) = g (L - 1 - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [hg]
    rw [dif_pos (by omega), dif_pos (by omega), rv_Psw, Psw_symm (fun h => by
      have := congrArg Fin.val (Fin.rev_injective h); simp at this)]
    exact congrArg₂ Psw (Fin.ext (by simp only [Fin.val_rev]; omega))
      (Fin.ext (by simp only [Fin.val_rev]; omega))
  rw [hHI, rv_sum, Finset.sum_congr rfl hg', Finset.sum_range_reflect]

lemma rv_Fv (v : Fin L → Lt d) : rv (Fv v) = Fv (v ∘ Fin.rev) := by
  ext c c'
  rw [rv_apply]
  show ∏ i, fL (v i) (c (Fin.rev i)) (c' (Fin.rev i)) = ∏ i, fL (v (Fin.rev i)) (c i) (c' i)
  rw [← Equiv.prod_comp Fin.revPerm (fun i => fL (v (Fin.rev i)) (c i) (c' i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

lemma cf_rv (v : Fin L → Lt d) (Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    cf v (rv Y) = cf (v ∘ Fin.rev) Y := by
  have e : (v ∘ Fin.rev) ∘ Fin.rev = v := by funext j; simp [Function.comp]
  have hv : Fv v = rv (Fv (v ∘ Fin.rev)) := by rw [rv_Fv, e]
  unfold cf
  rw [hv, ← rv_conjTranspose, ← rv_mul, trace_rv]

lemma rv_smul (c : ℂ) (A : Matrix (Cfg d L) (Cfg d L) ℂ) : rv (c • A) = c • rv A := rfl

lemma rv_padL_tp2 {o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    rv (padL d b L o 2 (tp2 A B)) = padL d b L (L - 2 - o) 2 (rv (tp2 A B)) := by
  have e1 : Fin.rev (⟨o, by omega⟩ : Fin L) = ⟨L - 2 - o + 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have e2 : Fin.rev (⟨o + 1, by omega⟩ : Fin L) = ⟨L - 2 - o, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [padL_tp2 hL, rv_mul, rv_loc, rv_loc, e1, e2]
  unfold tp2
  rw [rv_mul, rv_loc, rv_loc, padL_mul (by omega),
    padL_loc (by omega) b (Fin.rev 0) ⟨L - 2 - o + 1, by omega⟩ (by simp) _,
    padL_loc (by omega) b (Fin.rev 1) ⟨L - 2 - o, by omega⟩ (by simp) _]

/-- The reflection of a two-site operator `M` placed at offset `o` is `rv M` placed at the mirror
offset `L - 2 - o`. -/
lemma rv_padL {o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) :
    rv (padL d b L o 2 M) = padL d b L (L - 2 - o) 2 (rv M) := by
  conv_lhs => rw [complete_two M]
  conv_rhs => rw [complete_two M]
  simp only [map_sum, map_smul, rv_sum, rv_smul, rv_padL_tp2 hL]

/-! ### Reflection in a symmetric frame -/

lemma rhoW_wd (M : ℕ) (v : Fin (2 * M + 1) → Lt d) :
    rhoW (wd (-(M : ℤ)) v) = wd (-(M : ℤ)) (v ∘ Fin.rev) := by
  ext x : 1
  rw [rhoW_apply, wd_apply, wd_apply]
  unfold wfun
  by_cases h : -(M : ℤ) ≤ x ∧ x < -(M : ℤ) + (2 * M + 1 : ℕ)
  · rw [dif_pos h, dif_pos (by push_cast at h ⊢; omega)]
    simp only [Function.comp_apply]
    congr 1; apply Fin.ext; simp only [Fin.val_rev]; push_cast at h ⊢; omega
  · rw [dif_neg h, dif_neg (by push_cast at h ⊢; omega)]

lemma suppIn_rhoW {M : ℕ} {w : Word d} (h : SuppIn (Iv (-(M : ℤ)) (2 * M + 1)) (rhoW w)) :
    SuppIn (Iv (-(M : ℤ)) (2 * M + 1)) w := by
  obtain ⟨v, hv⟩ := suppIn_iff_exists.1 h
  have : w = wd (-(M : ℤ)) (v ∘ Fin.rev) := by rw [← rhoW_wd, ← hv, rhoW_rhoW]
  rw [this]; exact wd_supp _ _

lemma Rf_emb (M : ℕ) (Y : Matrix (Cfg d (2 * M + 1)) (Cfg d (2 * M + 1)) ℂ) :
    Rf (emb (-(M : ℤ)) (2 * M + 1) Y) = emb (-(M : ℤ)) (2 * M + 1) (rv Y) := by
  refine ext_coef fun w => ?_
  rw [Rf_apply]
  by_cases hw : SuppIn (Iv (-(M : ℤ)) (2 * M + 1)) w
  · obtain ⟨v, rfl⟩ := suppIn_iff_exists.1 hw
    rw [rhoW_wd, emb_apply_wd, emb_apply_wd, cf_rv]
  · rw [emb_apply_out _ _ hw, emb_apply_out _ _ (fun h => hw (suppIn_rhoW h))]

lemma toMat_Rf (M : ℕ) (v : Hs d) :
    toMat (-(M : ℤ)) (2 * M + 1) (Rf v) = rv (toMat (-(M : ℤ)) (2 * M + 1) v) := by
  refine ext_cf fun v' => ?_
  rw [cf_rv, cf_toMat, cf_toMat, Rf_apply, rhoW_wd]

lemma Rf_mem {M : ℕ} {v : Hs d} (hv : v ∈ HL (Iv (-(M : ℤ)) (2 * M + 1))) :
    Rf v ∈ HL (Iv (-(M : ℤ)) (2 * M + 1)) :=
  fun w hw => hv _ (fun h => hw (suppIn_rhoW h))

lemma Rf_mem_Loc {v : Hs d} (hv : v ∈ Loc d) : Rf v ∈ Loc d := by
  obtain ⟨N, hN⟩ := hv; exact ⟨N, Rf_mem hN⟩

/-! ### A reflection-symmetric bond -/

namespace Bond

variable (η : Bond d)

/-- `H_Λ = Σ_{x+1<L} h_{x,x+1}` in the frame `[b, b+L)`. -/
lemma HZ_eq_sum (b : ℤ) (L : ℕ) :
    η.HZ b L = ∑ x : Fin L, if x.val + 1 < L then padL d b L x.val 2 η.h else 0 := by
  unfold HZ
  rw [Ico_eq_image, Finset.sum_image (fun x _ y _ h => by
    apply Fin.ext; have : (x : ℤ) = y := by linarith
    exact_mod_cast this)]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold bondF
  have hx := x.isLt
  by_cases h : x.val + 1 < L
  · rw [dif_pos (by constructor <;> omega), if_pos h, add_sub_cancel_left, Int.toNat_natCast]
  · rw [dif_neg (by omega), if_neg h]

variable {η}

/-- If the bond is reflection symmetric (`rv h = h`, i.e. `P h P = h` for the swap `P` of the two
sites), the Hamiltonian of every frame is reflection invariant. -/
lemma rv_HZ (hR : rv η.h = η.h) (b : ℤ) (L : ℕ) : rv (η.HZ b L) = η.HZ b L := by
  set g : ℕ → Matrix (Cfg d L) (Cfg d L) ℂ := fun i =>
    if i + 1 < L then padL d b L i 2 η.h else 0 with hg
  have hHZ : η.HZ b L = ∑ i ∈ Finset.range (L - 1), g i := by
    rw [HZ_eq_sum]
    have h1 : (∑ x : Fin L, if x.val + 1 < L then padL d b L x.val 2 η.h else 0)
        = ∑ x : Fin L, g x := rfl
    rw [h1, Fin.sum_univ_eq_sum_range g L]
    exact (Finset.sum_subset (Finset.range_mono (Nat.sub_le L 1)) (fun i hi hni => by
      rw [Finset.mem_range] at hi hni
      exact if_neg (by omega))).symm
  have hg' : ∀ i ∈ Finset.range (L - 1), rv (g i) = g (L - 1 - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [hg]
    rw [if_pos (by omega), if_pos (by omega), rv_padL (by omega), hR,
      show L - 2 - i = L - 1 - 1 - i by omega]
  rw [hHZ, rv_sum, Finset.sum_congr rfl hg', Finset.sum_range_reflect]

lemma KΛ_Rf (hR : rv η.h = η.h) (M : ℕ) (v : Hs d) :
    η.KΛ (-(M : ℤ)) (2 * M + 1) (Rf v) = Rf (η.KΛ (-(M : ℤ)) (2 * M + 1) v) := by
  rw [η.KΛ_eq_emb, η.KΛ_eq_emb, Rf_emb, toMat_Rf, rv_sub, rv_mul, rv_mul, rv_HZ hR]

/-- The reflection commutes with the Liouvillian of a reflection-symmetric bond on local
vectors. -/
lemma Kfun_Rf (hR : rv η.h = η.h) {v : Hs d} (hv : v ∈ Loc d) : η.Kfun (Rf v) = Rf (η.Kfun v) := by
  obtain ⟨N, hN⟩ := hv
  have e1 := η.Kfun_eq hN (b := -((N + 1 : ℕ) : ℤ)) (L := 2 * (N + 1) + 1)
    (by push_cast; omega) (by push_cast; omega)
  have e2 := η.Kfun_eq (Rf_mem hN) (b := -((N + 1 : ℕ) : ℤ)) (L := 2 * (N + 1) + 1)
    (by push_cast; omega) (by push_cast; omega)
  rw [e1, e2, KΛ_Rf hR]

/-- **The reflection commutes with the dynamics of a reflection-symmetric bond**
(`τ_t ∘ ϱ = ϱ ∘ τ_t`, proof of lem:symmetries). -/
theorem Rf_U (hR : rv η.h = η.h) (t : ℝ) (v : Hs d) : Rf (η.U t v) = η.U t (Rf v) :=
  η.U_comm_of ((Rf (d := d)).toLinearIsometry.toContinuousLinearMap) (fun F O hF hO => by
    show ⟪η.Kfun F, Rf O⟫_ℂ = ⟪F, Rf (η.Kfun O)⟫_ℂ
    rw [← Kfun_Rf hR hO]
    exact η.Kloc_symm ⟨F, hF⟩ ⟨Rf O, Rf_mem_Loc hO⟩) t v

end Bond

/-- The swap bond is reflection symmetric. -/
lemma swapBond_rv_h : rv (swapBond d).h = (swapBond d).h := by
  rw [swapBond_h, rv_Psw, show Fin.rev (0 : Fin 2) = 1 from rfl, show Fin.rev (1 : Fin 2) = 0 from rfl,
    Psw_symm (by decide)]

lemma KΛ_Rf (M : ℕ) (v : Hs d) :
    KΛ (-(M : ℤ)) (2 * M + 1) (Rf v) = Rf (KΛ (-(M : ℤ)) (2 * M + 1) v) :=
  Bond.KΛ_Rf swapBond_rv_h M v

/-- The reflection commutes with the Liouvillian on local vectors. -/
lemma Kfun_Rf {v : Hs d} (hv : v ∈ Loc d) : (swapBond d).Kfun (Rf v) = Rf ((swapBond d).Kfun v) :=
  Bond.Kfun_Rf swapBond_rv_h hv

/-- **The reflection commutes with the dynamics** (`τ_t ∘ ϱ = ϱ ∘ τ_t`, proof of lem:symmetries). -/
theorem Rf_U (t : ℝ) (v : Hs d) : Rf (U t v) = U t (Rf v) :=
  Bond.Rf_U swapBond_rv_h t v

/-- `ϱ(q_x) = q_{-x}`. -/
lemma Rf_qv (q : Matrix (Fin d) (Fin d) ℂ) (x : ℤ) : Rf (qv q x) = qv q (-x) := by
  set M : ℕ := x.natAbs with hM
  have h1 : -(M : ℤ) ≤ x := by omega
  have h2 : x < -(M : ℤ) + (2 * M + 1 : ℕ) := by push_cast; omega
  have h1' : -(M : ℤ) ≤ -x := by omega
  have h2' : -x < -(M : ℤ) + (2 * M + 1 : ℕ) := by push_cast; omega
  have m1 : qv q x ∈ HL (Iv (-(M : ℤ)) (2 * M + 1)) :=
    HL_mono (Iv_subset h1 (by push_cast at h2 ⊢; omega)) (qv_mem (q := q) x)
  have m2 : qv q (-x) ∈ HL (Iv (-(M : ℤ)) (2 * M + 1)) :=
    HL_mono (Iv_subset h1' (by push_cast at h2' ⊢; omega)) (qv_mem (q := q) (-x))
  rw [← emb_eq_of_mem m1, ← emb_eq_of_mem m2, Rf_emb, toMat_qv h1 h2, toMat_qv h1' h2', rv_loc]
  congr 1
  refine congrArg (fun j => loc j q) (Fin.ext ?_)
  simp only [Fin.val_rev]
  omega

/-! ### Reflection and time-reversal symmetry of the charge correlations -/

namespace Bond

variable {η : Bond d} {q : Matrix (Fin d) (Fin d) ℂ}

/-- lem:symmetries for a reflection-symmetric bond: `⟨q_{-x}, U_t q_0⟩ = ⟨q_x, U_t q_0⟩`. -/
theorem corr_even (hR : rv η.h = η.h) (t : ℝ) (x : ℤ) :
    ⟪qv q (-x), η.U t (qv q 0)⟫_ℂ = ⟪qv q x, η.U t (qv q 0)⟫_ℂ := by
  have h := (Rf (d := d)).inner_map_map (qv q x) (η.U t (qv q 0))
  rw [Rf_U hR, Rf_qv, Rf_qv, neg_zero] at h; exact h

/-- lem:symmetries for a reflection-symmetric bond: `c_t(-x) = c_t(x)`. -/
theorem ct_even (hR : rv η.h = η.h) (t : ℝ) (x : ℤ) : η.ct q t (-x) = η.ct q t x := by
  unfold ct; rw [corr_even hR]

theorem corr_neg (hR : rv η.h = η.h) (t : ℝ) (x : ℤ) :
    ⟪qv q x, η.U (-t) (qv q 0)⟫_ℂ = conj ⟪qv q x, η.U t (qv q 0)⟫_ℂ := by
  have h1 : ⟪qv q x, η.U (-t) (qv q 0)⟫_ℂ = ⟪η.U t (qv q x), qv q 0⟫_ℂ :=
    (η.inner_U_left t _ _).symm
  have h2 : ⟪qv q 0, η.U t (qv q x)⟫_ℂ = ⟪qv q (-x), η.U t (qv q 0)⟫_ℂ := by
    rw [η.inner_qv_U (-x), neg_neg, Sh_qv, zero_add]
  rw [h1, ← inner_conj_symm, h2, corr_even hR]

/-- lem:symmetries for a reflection-symmetric bond: `c_{-t}(x) = c_t(x)`. -/
theorem ct_neg (hR : rv η.h = η.h) (t : ℝ) (x : ℤ) : η.ct q (-t) x = η.ct q t x := by
  unfold ct; rw [corr_neg hR, Complex.conj_re]

/-- Time reversal for a reflection-symmetric bond and Hermitian `q`. -/
theorem corr_time_reversal (hR : rv η.h = η.h) (hqH : qᴴ = q) (t : ℝ) (x : ℤ) :
    ⟪qv q x, η.U (-t) (qv q 0)⟫_ℂ = ⟪qv q x, η.U t (qv q 0)⟫_ℂ := by
  rw [corr_neg hR, η.corr_real hqH]

end Bond

section Corr

variable {q : Matrix (Fin d) (Fin d) ℂ}

/-- lem:symmetries: `⟨q_{-x}, U_t q_0⟩ = ⟨q_x, U_t q_0⟩` (reflection). -/
theorem corr_even (t : ℝ) (x : ℤ) :
    ⟪qv q (-x), U t (qv q 0)⟫_ℂ = ⟪qv q x, U t (qv q 0)⟫_ℂ :=
  Bond.corr_even swapBond_rv_h t x

/-- lem:symmetries: `c_t(-x) = c_t(x)`. -/
theorem ct_even (t : ℝ) (x : ℤ) : ct q t (-x) = ct q t x := Bond.ct_even swapBond_rv_h t x

theorem corr_neg (t : ℝ) (x : ℤ) :
    ⟪qv q x, U (-t) (qv q 0)⟫_ℂ = conj ⟪qv q x, U t (qv q 0)⟫_ℂ :=
  Bond.corr_neg swapBond_rv_h t x

/-- lem:symmetries: `c_{-t}(x) = c_t(x)`. -/
theorem ct_neg (t : ℝ) (x : ℤ) : ct q (-t) x = ct q t x := Bond.ct_neg swapBond_rv_h t x

/-- Time reversal: `⟨q_x, U_{-t} q_0⟩ = ⟨q_x, U_t q_0⟩` for Hermitian `q`. -/
theorem corr_time_reversal (hqH : qᴴ = q) (t : ℝ) (x : ℤ) :
    ⟪qv q x, U (-t) (qv q 0)⟫_ℂ = ⟪qv q x, U t (qv q 0)⟫_ℂ :=
  Bond.corr_time_reversal swapBond_rv_h hqH t x

end Corr

end Kpz.Setting
