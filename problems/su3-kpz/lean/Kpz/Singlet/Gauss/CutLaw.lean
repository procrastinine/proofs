import Kpz.Singlet.Gauss.TransferLaw
import Kpz.Singlet.Gauss.Factorize
import Kpz.TraceState.Pad
import Kpz.TraceState.LawLimit

/-!
# The charge transferred through a cut, in different volumes

`cutLaw q L n t` is the law of the charge `F(x'_n) - F(x_n)` that crosses the cut `n` of the open chain of `L`
sites in the two-measurement protocol. A counting field for this charge changes only the bond at the cut
(`conj_tlH_cut`), so its characteristic function is the trace of a cocycle with a two-site perturbation. By the
Lieb–Robinson bound the cocycle depends on the volume only through an exponentially small error, and

* `norm_charFun_cutLaw_sub_le`: the characteristic functions for the cut `n` of `L` sites and for the middle cut of
  `2R` sites, `R ≤ min(n, L - n)`, differ by at most `cutErr d R t`, uniformly in the counting field;
* `ae_cutLaw_le`: the transferred charge is at most `2 min(n, L - n) max|q|`.
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Kpz.TraceState Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

open Branch (chi chi_nonneg)

variable {d L : ℕ}

/-! ### A counting field changes one bond -/

/-- The change of the bond at the site `i` under a rotation of this site. -/
def siteTw (f : Fin d → ℝ) (i : Fin L) : Op d L :=
  dexp (fun w => -f (w i)) * bond (i : ℕ) * dexp (fun w => f (w i)) - bond (i : ℕ)

lemma siteTw_apply (f : Fin d → ℝ) (i : Fin L) (w w' : Config d L) :
    siteTw f i w w' = Complex.exp (Complex.I * (f (w' i) - f (w i))) * (bond (i : ℕ) : Op d L) w w' -
      (bond (i : ℕ) : Op d L) w w' := by
  rw [siteTw, Matrix.sub_apply]
  exact congrArg (· - _) (conj_dexp_apply (fun w => f (w i)) _ w w')

/-- A counting field for the charge at the cut `m + 1` changes only the bond `(m, m + 1)`. -/
theorem conj_tlH_cut (q : Fin d → ℝ) {m : ℕ} (hm : m < L) (μ : ℝ) :
    dexp (fun w => -(μ * altSum q (stk w (m + 1)))) * tlH d L *
        dexp (fun w : Config d L => μ * altSum q (stk w (m + 1))) =
      tlH d L + siteTw (fun a => μ * (-1) ^ m * q a) ⟨m, hm⟩ := by
  ext w w'
  refine (conj_dexp_apply (fun w : Config d L => μ * altSum q (stk w (m + 1))) (tlH d L) w w').trans ?_
  rw [Matrix.add_apply, siteTw_apply]
  unfold tlH
  rw [Matrix.sum_apply, Finset.mul_sum]
  have key : ∀ l ∈ range L,
      Complex.exp (Complex.I * (((μ * altSum q (stk w' (m + 1)) : ℝ) : ℂ) -
        ((μ * altSum q (stk w (m + 1)) : ℝ) : ℂ))) * (bond l : Op d L) w w' =
      (bond l : Op d L) w w' + (if l = m then
        Complex.exp (Complex.I * (((μ * (-1) ^ m * q (w' ⟨m, hm⟩) : ℝ) : ℂ) -
          ((μ * (-1) ^ m * q (w ⟨m, hm⟩) : ℝ) : ℂ))) * (bond m : Op d L) w w' - (bond m : Op d L) w w' else 0) := by
    intro l _
    by_cases h0 : (bond l : Op d L) w w' = 0
    · have z1 : (if l = m then
        Complex.exp (Complex.I * (((μ * (-1) ^ m * q (w' ⟨m, hm⟩) : ℝ) : ℂ) -
          ((μ * (-1) ^ m * q (w ⟨m, hm⟩) : ℝ) : ℂ))) * (bond m : Op d L) w w' - (bond m : Op d L) w w' else 0) = 0 := by
        split_ifs with h
        · subst h; rw [h0, mul_zero, sub_zero]
        · rfl
      rw [z1, h0, mul_zero, add_zero]
    -- a bond connects only configurations with the same positions at the other cuts
    have hsame : ∀ j, j ≠ l + 1 → altSum q (stk w j) = altSum q (stk w' j) := fun j hj => by
      have hc := bond_commute_diagonal_stk (d := d) (L := L) (fun s => ((altSum q s : ℝ) : ℂ)) hj
      have e := congrFun (congrFun hc.eq w) w'
      rw [mul_diagonal, diagonal_mul] at e
      exact Complex.ofReal_injective (mul_left_cancel₀ h0 (e.trans (mul_comm _ _))).symm
    by_cases h1 : l = m
    · subst h1
      rw [ite_eq_left rfl]
      have h2 := hsame l (by omega)
      have e1 : ∀ v : Config d L, altSum q (stk v (l + 1)) = altSum q (stk v l) + (-1) ^ l * q (v ⟨l, hm⟩) :=
        fun v => by rw [stk_succ v hm, altSum_push, neg_one_pow_length_stk v hm.le]
      have e2 : ((μ * altSum q (stk w' (l + 1)) : ℝ) : ℂ) - ((μ * altSum q (stk w (l + 1)) : ℝ) : ℂ) =
          ((μ * (-1) ^ l * q (w' ⟨l, hm⟩) : ℝ) : ℂ) - ((μ * (-1) ^ l * q (w ⟨l, hm⟩) : ℝ) : ℂ) := by
        rw [e1, e1, h2]; push_cast; ring
      rw [e2]; ring
    · rw [ite_eq_right h1, add_zero, hsame (m + 1) (by omega), sub_self, mul_zero, Complex.exp_zero, one_mul]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq' (range L) m,
    ite_eq_left (mem_range.2 hm)]

lemma siteTw_conjTranspose (f : Fin d → ℝ) (i : Fin L) : (siteTw f i : Op d L)ᴴ = siteTw f i := by
  ext w w'
  rw [conjTranspose_apply, siteTw_apply, siteTw_apply]
  have hb : ∀ v v' : Config d L, star ((bond (i : ℕ) : Op d L) v v') = (bond (i : ℕ) : Op d L) v' v := fun v v' => by
    rw [← conjTranspose_apply, bond_conjTranspose]
  rw [star_sub, star_mul', hb]
  congr 2
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal]; ring

/-- The rotation of one site is local. -/
lemma dexp_site_eq_loc (f : Fin d → ℝ) (i : Fin L) :
    (dexp (fun w : Config d L => f (w i)) : Op d L) =
      Lax.loc i (diagonal fun a => Complex.exp (Complex.I * f a)) :=
  (siteOp_diagonal i fun a => Complex.exp (Complex.I * f a)).symm

lemma isLoc_dexp_site (f : Fin d → ℝ) {S : Finset (Fin L)} {i : Fin L} (hi : i ∈ S) :
    IsLoc S (dexp (fun w : Config d L => f (w i)) : Op d L) := by
  refine ⟨fun w w' ⟨k, _, hne⟩ => ?_, fun w w' u u' hwu hwu' hww' huu' => ?_⟩
  · exact diagonal_apply_ne _ fun h => hne (by rw [h])
  · unfold dexp
    rw [diagonal_apply, diagonal_apply]
    have hiff : w = w' ↔ u = u' := by
      constructor
      · intro h; funext k
        by_cases hk : k ∈ S
        · rw [← hwu k hk, ← hwu' k hk, h]
        · exact huu' k hk
      · intro h; funext k
        by_cases hk : k ∈ S
        · rw [hwu k hk, hwu' k hk, h]
        · exact hww' k hk
    simp only [hwu i hi]
    exact if_congr hiff rfl rfl

lemma isLoc_siteTw (f : Fin d → ℝ) (i : Fin L) :
    IsLoc (sites (i : ℕ) (i + 1)) (siteTw f i : Op d L) := by
  have hi : i ∈ sites (L := L) (i : ℕ) (i + 1) := mem_sites.2 ⟨le_rfl, by omega⟩
  exact ((((isLoc_dexp_site (fun a => -f a) hi).mul (isLoc_bond _)).mul (isLoc_dexp_site f hi)).sub (isLoc_bond _))

/-- The Hilbert–Schmidt norm of the two-site bond. -/
def bondK (d : ℕ) : ℝ := opN (singletBond (1 : Matrix (Fin d) (Fin d) ℂ) (0 : Fin 2) 1)

lemma n2_bond_le [NeZero d] (l : ℕ) : n2 (bond l : Op d L) ≤ bondK d := by
  by_cases h : l + 1 < L
  · rw [bond_of_lt h, tl_eq_singletBond, ← padL_singletBond (by omega : l + 2 ≤ L) 0]
    exact (n2_le_opN _).trans (opN_padL_le (by omega) 0 _)
  · rw [bond_of_ge (by omega), n2_eq, norm_zero, zero_div]; exact opN_nonneg _

lemma n2_siteTw_le [NeZero d] (f : Fin d → ℝ) (i : Fin L) : n2 (siteTw f i : Op d L) ≤ 2 * bondK d := by
  have hd : (0 : ℝ) < (d : ℝ) ^ L := by have := Nat.pos_of_ne_zero (NeZero.ne d); positivity
  have h1 : ‖(siteTw f i : Op d L)‖ ≤ 2 * ‖(bond (i : ℕ) : Op d L)‖ := by
    have h2 : (2 : ℝ) * ‖(bond (i : ℕ) : Op d L)‖ = ‖((2 : ℂ) • (bond (i : ℕ) : Op d L))‖ := by
      rw [norm_smul, Complex.norm_ofNat]
    rw [h2, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
    refine Real.rpow_le_rpow (by positivity) (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ =>
      Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)) (by norm_num)
    rw [siteTw_apply, Matrix.smul_apply, norm_smul, Complex.norm_ofNat]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, show Complex.I * ((f (w' i) : ℂ) - f (w i)) = ((f (w' i) - f (w i) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    linarith
  have h3 := n2_bond_le (d := d) (L := L) (i : ℕ)
  rw [n2_eq] at h3 ⊢
  calc _ ≤ 2 * ‖(bond (i : ℕ) : Op d L)‖ / √((d : ℝ) ^ L) := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ = 2 * (‖(bond (i : ℕ) : Op d L)‖ / √((d : ℝ) ^ L)) := by ring
    _ ≤ _ := by linarith

/-! ### Windows of a longer chain -/

section Pad

variable [NeZero d]

private lemma padL_padL {o r l : ℕ} (h : o + r ≤ L) (hl : l + 2 ≤ r) (Z : Op d 2) :
    Rows.padL d 0 L o r (Rows.padL d 0 r l 2 Z) = Rows.padL d 0 L (o + l) 2 Z := by
  have h1 : Setting.emb (d := d) 0 L (Rows.padL d 0 L o r (Rows.padL d 0 r l 2 Z)) =
      Setting.emb 0 L (Rows.padL d 0 L (o + l) 2 Z) := by
    rw [Setting.emb_padL h, ← Setting.Bond.padL_shift 0 (o : ℤ) r l 2 Z, Setting.emb_padL hl,
      Setting.emb_padL (by omega)]
    congr 1; push_cast; ring
  rw [← Setting.toMat_emb 0 (Rows.padL d 0 L o r _), h1, Setting.toMat_emb]

lemma padL_bond {o r : ℕ} (h : o + r ≤ L) (l : ℕ) :
    Rows.padL d 0 L o r (bond l : Op d r) = if l + 1 < r then bond (o + l) else 0 := by
  split_ifs with hl
  · rw [bond_of_lt hl, bond_of_lt (show o + l + 1 < L by omega), tl_eq_singletBond, tl_eq_singletBond,
      ← padL_singletBond (by omega : l + 2 ≤ r) 0, ← padL_singletBond (by omega : o + l + 2 ≤ L) 0]
    exact padL_padL h (by omega) _
  · rw [bond_of_ge (by omega), map_zero]

/-- The Hamiltonian of the chain of `2R` sites, inside a longer chain, is a window Hamiltonian. -/
lemma padL_tlH {m R : ℕ} (hR : 2 ≤ R) (hm : R ≤ m + 1) (hL : m + 1 + R ≤ L) :
    Rows.padL d 0 L (m + 1 - R) (2 * R) (tlH d (2 * R)) = win (m - 1) (m + 1) (R - 2) := by
  unfold tlH win
  rw [map_sum]
  simp only [padL_bond (show m + 1 - R + 2 * R ≤ L by omega)]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun l => m + 1 - R + l) (fun l => l - (m + 1 - R)) ?_ ?_ ?_ ?_ ?_
  · intro l hl; simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; omega
  · intro l hl; simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; omega
  · intro l hl; simp only [Finset.mem_filter, Finset.mem_range] at hl; omega
  · intro l hl; simp only [Finset.mem_filter, Finset.mem_range] at hl; omega
  · intro l _; rfl

lemma padL_siteTw {o r : ℕ} (h : o + r ≤ L) (f : Fin d → ℝ) (i : Fin r) (hi : (i : ℕ) + 1 < r) :
    Rows.padL d 0 L o r (siteTw f i : Op d r) = siteTw f ⟨o + i, by omega⟩ := by
  unfold siteTw
  rw [map_sub, Rows.padL_mul h, Rows.padL_mul h, padL_bond h, ite_eq_left hi, dexp_site_eq_loc (fun a => -f a) i,
    dexp_site_eq_loc f i, dexp_site_eq_loc (fun a => -f a) (⟨o + i, by omega⟩ : Fin L),
    dexp_site_eq_loc f (⟨o + i, by omega⟩ : Fin L), Rows.padL_loc h 0 i ⟨o + i, by omega⟩ rfl,
    Rows.padL_loc h 0 i ⟨o + i, by omega⟩ rfl]

/-- The normalized trace does not change under padding. -/
lemma tau_padL {o r : ℕ} (h : o + r ≤ L) (X : Op d r) : TraceState.tau (Rows.padL d 0 L o r X) = TraceState.tau X := by
  have e : ∀ {N : ℕ} (b : ℤ) (Y : Op d N), TraceState.tau Y = inner ℂ (Setting.emb (d := d) b N 1) (Setting.emb b N Y) :=
    fun b Y => by rw [Setting.inner_emb]; simp [TraceState.tau, div_eq_mul_inv, mul_comm]
  rw [e 0, Setting.emb_padL h, e (0 + (o : ℤ))]
  congr 1
  rw [← Experiment.pad_identity h 0, Setting.emb_padL h]

lemma padL_coc {o r : ℕ} (h : o + r ≤ L) (H B : Op d r) (t : ℝ) :
    Rows.padL d 0 L o r (coc H B t) = coc (Rows.padL d 0 L o r H) (Rows.padL d 0 L o r B) t := by
  obtain ⟨P, hP⟩ : ∃ P, P = Experiment.padStar (d := d) h 0 := ⟨_, rfl⟩
  have hPa : ∀ X : Op d r, Rows.padL d 0 L o r X = P X := fun X => by rw [hP]; rfl
  have hexp : ∀ (X : Op d r) (s : ℝ), P (expI X s) = expI (P X) s := fun X s => by
    unfold expI
    refine (NormedSpace.map_exp P P.toAlgHom.toLinearMap.continuous_of_finiteDimensional _).trans ?_
    congr 1
    rw [← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul]
  simp only [hPa]
  unfold coc
  rw [map_mul, hexp, hexp, map_add]

end Pad

/-! ### The law at a cut -/

/-- The error made by a change of the volume. -/
def cutErr (d R : ℕ) (t : ℝ) : ℝ := 64 * bondK d * |t| * Real.exp (16 * d * |t|) / 4 ^ R

lemma cutErr_nonneg (d R : ℕ) (t : ℝ) : 0 ≤ cutErr d R t := by
  unfold cutErr; have : 0 ≤ bondK d := opN_nonneg _; positivity

lemma tendsto_cutErr (d : ℕ) (t : ℝ) : Tendsto (fun R => cutErr d R t) atTop (𝓝 0) := by
  unfold cutErr
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).const_mul
    (64 * bondK d * |t| * Real.exp (16 * d * |t|))
  rw [mul_zero] at h
  refine h.congr fun R => ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

section Law

variable [NeZero d]

/-- The characteristic function is the trace of a cocycle with a two-site perturbation. -/
lemma charFun_cutLaw (q : Fin d → ℝ) {m : ℕ} (hm : m < L) (t μ : ℝ) :
    charFun (cutLaw q L (m + 1) t : Measure ℝ) μ =
      TraceState.tau (coc (tlH d L) (siteTw (fun a => μ * (-1) ^ m * q a) ⟨m, hm⟩) t) := by
  have h := pairE_eq_tau (fun w : Config d L => μ * altSum q (stk w (m + 1))) tlH_conjTranspose t
  rw [conj_tlH_cut q hm μ] at h
  rw [cutLaw, ProbabilityMeasure.coe_mk, charFun_pairLaw, coc, ← h, pairC]
  refine congrArg (· / (d : ℂ) ^ L) (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_)
  refine congrArg (fun x => (tw (tlH d L) t w w' : ℂ) * Complex.exp x) ?_
  unfold cutDiff
  push_cast; ring

/-- The cocycles in two volumes. -/
lemma norm_tau_coc_sub_le {m R : ℕ} (hR : 2 ≤ R) (hm : R ≤ m + 1) (hL : m + 1 + R ≤ L) (f : Fin d → ℝ) (t : ℝ) :
    ‖TraceState.tau (coc (tlH d L) (siteTw f ⟨m, by omega⟩) t) -
      TraceState.tau (coc (tlH d (2 * R)) (siteTw f ⟨R - 1, by omega⟩) t)‖ ≤ cutErr d R t := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hpad : m + 1 - R + 2 * R ≤ L := by omega
  have e1 : TraceState.tau (coc (tlH d (2 * R)) (siteTw f ⟨R - 1, by omega⟩) t) =
      TraceState.tau (coc (win (m - 1) (m + 1) (R - 2)) (siteTw f ⟨m, by omega⟩ : Op d L) t) := by
    rw [← tau_padL hpad, padL_coc hpad, padL_tlH hR hm hL, padL_siteTw hpad f _ (by simp only; omega)]
    congr 3
    ext; simp only; omega
  rw [e1, ← tau_sub]
  have hs := siteTw_conjTranspose f (⟨m, by omega⟩ : Fin L)
  have h1 := norm_coc_tlH_sub_win_le hd (show m ≤ m + 1 by omega) (show 1 ≤ R - 1 by omega) hs
    (isLoc_siteTw f (⟨m, by omega⟩ : Fin L)) t
  rw [show R - 1 - 1 = R - 2 by omega] at h1
  have hsq : 0 < √((d : ℝ) ^ L) := Real.sqrt_pos.2 (by positivity)
  refine (norm_tau_le hd _).trans ?_
  rw [n2_eq]
  refine (div_le_div_of_nonneg_right h1 hsq.le).trans ?_
  have h2 := n2_siteTw_le f (⟨m, by omega⟩ : Fin L)
  rw [n2_eq] at h2
  have h4 : (4 : ℝ) ^ R = 4 ^ (R - 1) * 4 := by rw [← pow_succ]; congr 1; omega
  have hexp := Real.exp_pos (16 * d * |t|)
  calc _ = 2 * |t| * Real.exp (16 * d * |t|) / 4 ^ (R - 1) *
        (‖(siteTw f ⟨m, by omega⟩ : Op d L)‖ / √((d : ℝ) ^ L)) := by push_cast; ring
    _ ≤ 2 * |t| * Real.exp (16 * d * |t|) / 4 ^ (R - 1) * (2 * bondK d) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ cutErr d R t := by
        have hb : 0 ≤ bondK d := opN_nonneg _
        unfold cutErr; rw [h4, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ bondK d * |t| * Real.exp (16 * d * |t|) * 4 ^ (R - 1) := by positivity
        nlinarith

/-! ### Time reversal -/

omit [NeZero d] in
/-- The two-measurement law is symmetric, because the Hamiltonian is a symmetric matrix. -/
lemma tw_tlH_comm (t : ℝ) (w w' : Config d L) : tw (tlH d L) t w w' = tw (tlH d L) t w' w := by
  have h : (tlH d L)ᵀ = tlH d L := by
    unfold tlH; rw [transpose_sum]; exact Finset.sum_congr rfl fun l _ => bond_transpose l
  have h1 : (expI (tlH d L) t)ᵀ = expI (tlH d L) t := by
    unfold expI; rw [← Matrix.exp_transpose, transpose_smul, transpose_smul, h]
  unfold tw
  rw [← h1, transpose_apply, h1]

omit [NeZero d] in
/-- The transferred charge has a symmetric law. -/
lemma pairC_neg (q : Fin d → ℝ) (n : ℕ) (t : ℝ) (g : ℝ → ℂ) :
    pairC (d := d) (L := L) t (fun w w' => g (cutDiff q L n w w')) =
      pairC (d := d) (L := L) t (fun w w' => g (-cutDiff q L n w w')) := by
  unfold pairC
  rw [Finset.sum_comm]
  refine congrArg (· / (d : ℂ) ^ L) (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_)
  rw [tw_tlH_comm]
  refine congrArg (fun x => (tw (tlH d L) t w w' : ℂ) * g x) ?_
  unfold cutDiff; ring

lemma charFun_cutLaw_neg (q : Fin d → ℝ) (L n : ℕ) (t μ : ℝ) :
    charFun (cutLaw q L n t : Measure ℝ) (-μ) = charFun (cutLaw q L n t : Measure ℝ) μ := by
  rw [cutLaw, ProbabilityMeasure.coe_mk, charFun_pairLaw, charFun_pairLaw,
    pairC_neg q n t fun x => Complex.exp (μ * (x : ℂ) * Complex.I)]
  refine congrArg (pairC t) ?_
  funext w w'
  refine congrArg Complex.exp ?_
  push_cast; ring

/-- **The transferred charge in different volumes**: the characteristic functions for the cut `n` of the chain of `L`
sites and for the middle cut of the chain of `2R` sites, `2 ≤ R ≤ min(n, L - n)`, are exponentially close, uniformly
in the counting field. -/
theorem norm_charFun_cutLaw_sub_le (q : Fin d → ℝ) {n R : ℕ} (hR : 2 ≤ R) (hn : R ≤ n) (hL : n + R ≤ L) (t μ : ℝ) :
    ‖charFun (cutLaw q L n t : Measure ℝ) μ - charFun (cutLaw q (2 * R) R t : Measure ℝ) μ‖ ≤ cutErr d R t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (-1) ^ m * (-1) ^ (R - 1) := ⟨_, rfl⟩
  have hs1 : s = 1 ∨ s = -1 := by
    rcases neg_one_pow_eq_or ℝ m with h | h <;> rcases neg_one_pow_eq_or ℝ (R - 1) with h' | h' <;>
      rw [hs, h, h'] <;> norm_num
  have h1 : charFun (cutLaw q (2 * R) R t : Measure ℝ) μ = charFun (cutLaw q (2 * R) R t : Measure ℝ) (μ * s) := by
    rcases hs1 with h | h <;> rw [h]
    · rw [mul_one]
    · rw [mul_neg_one, charFun_cutLaw_neg]
  have h2 : charFun (cutLaw q (2 * R) R t : Measure ℝ) (μ * s) =
      TraceState.tau (coc (tlH d (2 * R)) (siteTw (fun a => μ * (-1) ^ m * q a) ⟨R - 1, by omega⟩) t) := by
    have h3 := charFun_cutLaw (L := 2 * R) q (show R - 1 < 2 * R by omega) t (μ * s)
    rw [show R - 1 + 1 = R by omega] at h3
    rw [h3]
    congr 3
    funext a
    rw [hs]
    have : ((-1 : ℝ) ^ (R - 1)) * (-1) ^ (R - 1) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (μ * (-1) ^ m * q a) * this
  rw [h1, h2, charFun_cutLaw q (by omega : m < L)]
  exact norm_tau_coc_sub_le hR hn hL _ t

/-! ### The size of the transferred charge -/

omit [NeZero d] in
lemma abs_altSum_sub_le (q : Fin d → ℝ) (w : Config d L) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) :
    |altSum q (stk w b) - altSum q (stk w a)| ≤ ((b : ℝ) - a) * Colour.qn q := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [stk_succ w (by omega : b < L), altSum_push]
    have h1 := ih (by omega)
    have h2 : |(-1 : ℝ) ^ (stk w b).length * q (w ⟨b, by omega⟩)| ≤ Colour.qn q := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact Colour.abs_q_le q _
    have h3 := abs_add_le (altSum q (stk w b) - altSum q (stk w a)) ((-1 : ℝ) ^ (stk w b).length * q (w ⟨b, by omega⟩))
    rw [show altSum q (stk w b) + (-1 : ℝ) ^ (stk w b).length * q (w ⟨b, by omega⟩) - altSum q (stk w a) =
      altSum q (stk w b) - altSum q (stk w a) + (-1 : ℝ) ^ (stk w b).length * q (w ⟨b, by omega⟩) by ring]
    push_cast
    linarith

omit [NeZero d] in
/-- At most the charge of the shorter part can be transferred. -/
lemma abs_cutDiff_le (q : Fin d → ℝ) {n : ℕ} (hn : n ≤ L) {w w' : Config d L} (he : stk w L = stk w' L) :
    |cutDiff q L n w w'| ≤ 2 * (min n (L - n) : ℕ) * Colour.qn q := by
  have h0 : ∀ v : Config d L, altSum q (stk v 0) = 0 := fun v => by rw [stk_zero]; rfl
  unfold cutDiff
  rcases min_choice n (L - n) with h | h <;> rw [h]
  · have h1 := abs_altSum_sub_le q w (Nat.zero_le n) hn
    have h2 := abs_altSum_sub_le q w' (Nat.zero_le n) hn
    rw [h0, sub_zero, Nat.cast_zero, sub_zero] at h1 h2
    exact (abs_sub _ _).trans (by linarith)
  · have h1 := abs_altSum_sub_le q w hn le_rfl
    have h2 := abs_altSum_sub_le q w' hn le_rfl
    rw [Nat.cast_sub hn]
    have h3 := abs_sub (altSum q (stk w L) - altSum q (stk w n)) (altSum q (stk w' L) - altSum q (stk w' n))
    rw [show altSum q (stk w L) - altSum q (stk w n) - (altSum q (stk w' L) - altSum q (stk w' n)) =
      altSum q (stk w' n) - altSum q (stk w n) by rw [he]; ring] at h3
    linarith

omit [NeZero d] in
/-- Almost sure statements about the law of a function of a pair. -/
lemma ae_pairLaw (t : ℝ) (f : Config d L → Config d L → ℝ) {p : ℝ → Prop}
    (h : ∀ w w', stk w L = stk w' L → p (f w w')) : ∀ᵐ x ∂(pairLaw t f), p x := by
  unfold pairLaw
  rw [ae_finsetSum_measure_iff]
  intro w _
  rw [ae_finsetSum_measure_iff]
  intro w' _
  by_cases he : stk w L = stk w' L
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    exact h w w' he
  · have hz : tw (tlH d L) t w w' = 0 :=
      tw_eq_zero_of_commute (D := fun w => if stk w L = stk w' L then (1 : ℂ) else 0)
        (tlH_commute_diagonal_last (fun v => if v = stk w' L then (1 : ℂ) else 0) le_rfl) t
        (by simp [he])
    rw [hz, zero_div, ENNReal.ofReal_zero, zero_smul]
    simp

lemma ae_cutLaw_le (q : Fin d → ℝ) {n : ℕ} (hn : n ≤ L) (t : ℝ) :
    ∀ᵐ x ∂(cutLaw q L n t : Measure ℝ), |x| ≤ 2 * (min n (L - n) : ℕ) * Colour.qn q := by
  rw [cutLaw, ProbabilityMeasure.coe_mk]
  exact ae_pairLaw t _ fun w w' he => abs_cutDiff_le q hn he

end Law

end Kpz.Singlet
