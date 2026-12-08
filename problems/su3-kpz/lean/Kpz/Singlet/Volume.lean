import Kpz.Singlet.Lower

/-! Independence of the volume (eq:singlet-LR) and the infinite-volume form of
thm:singlet-bond.

The chain of `2n` sites is embedded in the middle of the chain of `2n + 2` sites. The embedding
maps the Hamiltonian to the Hamiltonian without its two extreme bonds and the staggered charge of
the left half to minus the staggered charge of the left half, up to the charge of the first
site, which is conserved by the truncated dynamics. The variance of the transferred charge of
the short chain is therefore the variance in the long chain for the truncated dynamics. The
charge of the left half changes only through the bond at the cut, so by the Lieb--Robinson
comparison (`Kpz.Singlet.lr_window`) the truncation of the dynamics changes the transferred
charge by `O(|t| e^{40 d |t|} 4^{-n})` in the normalized Hilbert--Schmidt norm. Hence the
square roots of the variances form a Cauchy sequence, with an explicit rate. -/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius Kronecker

namespace Kpz.Singlet

open Branch (chi chi_nonneg)

variable {d L : ℕ}

/-! ### The embedding of the chain of `L` sites in the middle of the chain of `L + 2` sites -/

/-- The middle part of a configuration. -/
def mid (w : Config d (L + 2)) : Config d L := fun i => w ⟨i.val + 1, by omega⟩

/-- A configuration of `L + 2` sites is its two extreme letters and its middle part. -/
def endsEquiv (d L : ℕ) : Config d (L + 2) ≃ (Fin d × Fin d) × Config d L where
  toFun w := ((w ⟨0, by omega⟩, w ⟨L + 1, by omega⟩), mid w)
  invFun p := fun i =>
    if h0 : i.val = 0 then p.1.1
    else if hL : i.val = L + 1 then p.1.2 else p.2 ⟨i.val - 1, by omega⟩
  left_inv w := by
    funext i
    dsimp only
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0]
      exact congrArg w (Fin.ext h0.symm)
    · rw [dite_eq_right h0]
      by_cases hL : i.val = L + 1
      · rw [dite_eq_left hL]
        exact congrArg w (Fin.ext hL.symm)
      · rw [dite_eq_right hL]
        exact congrArg w (Fin.ext (show i.val - 1 + 1 = i.val by omega))
  right_inv p := by
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun j => ?_)
    · simp
    · simp
    · have hj := j.isLt
      simp only [mid]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      rfl

/-- The operator `A` acting on the middle `L` sites of the chain of `L + 2` sites. -/
def emb (A : Op d L) : Op d (L + 2) :=
  ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ A).submatrix (endsEquiv d L) (endsEquiv d L)

theorem emb_apply (A : Op d L) (w w' : Config d (L + 2)) :
    emb A w w' = if w ⟨0, by omega⟩ = w' ⟨0, by omega⟩ ∧ w ⟨L + 1, by omega⟩ = w' ⟨L + 1, by omega⟩
      then A (mid w) (mid w') else 0 := by
  show (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (w ⟨0, _⟩, w ⟨L + 1, _⟩)
    (w' ⟨0, _⟩, w' ⟨L + 1, _⟩) * A (mid w) (mid w') = _
  rw [Matrix.one_apply]
  simp only [Prod.mk.injEq]
  split_ifs <;> simp

theorem emb_mul (A B : Op d L) : emb (A * B) = emb A * emb B := by
  rw [emb, emb, emb, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem emb_one : emb (1 : Op d L) = 1 := by
  rw [emb, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem emb_zero : emb (0 : Op d L) = 0 := by
  ext w w'; rw [emb_apply]; split_ifs <;> rfl

theorem emb_add (A B : Op d L) : emb (A + B) = emb A + emb B := by
  ext w w'
  rw [Matrix.add_apply, emb_apply, emb_apply, emb_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem emb_neg (A : Op d L) : emb (-A) = -emb A := by
  ext w w'
  rw [Matrix.neg_apply, emb_apply, emb_apply, Matrix.neg_apply]
  split_ifs <;> simp

theorem emb_sub (A B : Op d L) : emb (A - B) = emb A - emb B := by
  rw [sub_eq_add_neg, emb_add, emb_neg, sub_eq_add_neg]

theorem emb_smul (c : ℂ) (A : Op d L) : emb (c • A) = c • emb A := by
  ext w w'
  rw [Matrix.smul_apply, emb_apply, emb_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem emb_rsmul (c : ℝ) (A : Op d L) : emb (c • A) = c • emb A := by
  ext w w'
  rw [Matrix.smul_apply, emb_apply, emb_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- The embedding as a ring homomorphism. -/
def embHom : Op d L →+* Op d (L + 2) where
  toFun := emb
  map_one' := emb_one
  map_mul' := emb_mul
  map_zero' := emb_zero
  map_add' := emb_add

theorem emb_sum {α : Type*} (s : Finset α) (f : α → Op d L) :
    emb (∑ i ∈ s, f i) = ∑ i ∈ s, emb (f i) := map_sum embHom f s

theorem continuous_emb : Continuous (emb : Op d L → Op d (L + 2)) := by
  refine continuous_matrix fun w w' => ?_
  simp only [emb_apply]
  split_ifs
  · exact continuous_id.matrix_elem _ _
  · exact continuous_const

theorem emb_conjTranspose (A : Op d L) : emb Aᴴ = (emb A)ᴴ := by
  ext w w'
  rw [conjTranspose_apply, emb_apply, emb_apply, conjTranspose_apply]
  by_cases h : w ⟨0, by omega⟩ = w' ⟨0, by omega⟩ ∧ w ⟨L + 1, by omega⟩ = w' ⟨L + 1, by omega⟩
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), star_zero]

theorem trace_emb (A : Op d L) : trace (emb A) = (d : ℂ) ^ 2 * trace A := by
  have h : trace (emb A) = trace ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ A) := by
    unfold emb Matrix.trace
    exact Equiv.sum_comp (endsEquiv d L)
      (fun p => ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ A) p p)
  rw [h, Matrix.trace_kronecker, Matrix.trace_one]
  simp [sq]

theorem hs_emb (A : Op d L) : hs (emb A) = (d : ℝ) ^ 2 * hs A := by
  unfold hs
  rw [← emb_conjTranspose, ← emb_mul, trace_emb]
  have : ((d : ℂ) ^ 2 * trace (Aᴴ * A)).re = (d : ℝ) ^ 2 * (trace (Aᴴ * A)).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact this

theorem emb_expI (H : Op d L) (t : ℝ) : emb (expI H t) = expI (emb H) t := by
  unfold expI
  have h := NormedSpace.map_exp (embHom (d := d) (L := L)) continuous_emb (t • (Complex.I • H))
  have h2 : emb (NormedSpace.exp (t • (Complex.I • H))) =
      NormedSpace.exp (emb (t • (Complex.I • H))) := h
  rw [h2, emb_rsmul, emb_smul]

theorem emb_evo (H : Op d L) (t : ℝ) (A : Op d L) : emb (evo H t A) = evo (emb H) t (emb A) := by
  unfold evo
  rw [emb_mul, emb_mul, emb_expI, emb_expI]

theorem emb_diagonal (g : Config d L → ℂ) :
    emb (diagonal g) = diagonal fun w : Config d (L + 2) => g (mid w) := by
  ext w w'
  rw [emb_apply, diagonal_apply, diagonal_apply]
  by_cases h : w = w'
  · subst h; simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd ((endsEquiv d L).injective (Prod.ext (Prod.ext h1.1 h1.2) h2)) h
    · rfl
    · rfl

theorem emb_bond {l : ℕ} (h : l + 1 < L) : emb (bond l : Op d L) = bond (l + 1) := by
  rw [bond_of_lt h, bond_of_lt (show l + 1 + 1 < L + 2 by omega)]
  ext w w'
  rw [emb_apply, tl_apply, tl_apply]
  have key : ((w ⟨0, by omega⟩ = w' ⟨0, by omega⟩ ∧ w ⟨L + 1, by omega⟩ = w' ⟨L + 1, by omega⟩) ∧
      AgreeOff (mid w) (mid w') ⟨l, by omega⟩ ⟨l + 1, h⟩) ↔
      AgreeOff w w' ⟨l + 1, by omega⟩ ⟨l + 1 + 1, by omega⟩ := by
    constructor
    · rintro ⟨⟨h0, hL⟩, hm⟩ k hk1 hk2
      by_cases k0 : k.val = 0
      · rw [show k = ⟨0, by omega⟩ from Fin.ext k0]; exact h0
      · by_cases kL : k.val = L + 1
        · rw [show k = ⟨L + 1, by omega⟩ from Fin.ext kL]; exact hL
        · have := hm ⟨k.val - 1, by omega⟩
            (by simp only [Ne, Fin.ext_iff] at hk1 hk2 ⊢; omega)
            (by simp only [Ne, Fin.ext_iff] at hk1 hk2 ⊢; omega)
          have e : (⟨k.val - 1 + 1, by omega⟩ : Fin (L + 2)) = k :=
            Fin.ext (show k.val - 1 + 1 = k.val by omega)
          unfold mid at this
          simpa only [e] using this
    · intro hA
      refine ⟨⟨hA ⟨0, by omega⟩ (by fin_omega) (by fin_omega),
        hA ⟨L + 1, by omega⟩ (by simp only [Ne, Fin.ext_iff]; omega)
          (by simp only [Ne, Fin.ext_iff]; omega)⟩, ?_⟩
      intro k hk1 hk2
      exact hA ⟨k.val + 1, by omega⟩ (by simp only [Ne, Fin.ext_iff] at hk1 hk2 ⊢; omega)
        (by simp only [Ne, Fin.ext_iff] at hk1 hk2 ⊢; omega)
  rw [← ite_and]
  exact if_congr ⟨fun hh => ⟨hh.2.1, hh.2.2.1, key.1 ⟨hh.1, hh.2.2.2⟩⟩,
    fun hh => ⟨(key.2 hh.2.2).1, hh.1, hh.2.1, (key.2 hh.2.2).2⟩⟩ rfl rfl

/-- The Hamiltonian of the short chain is mapped to the Hamiltonian of the long chain without its
two extreme bonds. -/
theorem emb_tlH {a b r : ℕ} (ha : a = r + 1) (hb : b + r + 1 = L) :
    emb (tlH d L) = (win a b r : Op d (L + 2)) := by
  unfold tlH win
  rw [emb_sum, Finset.sum_range_succ' _ (L + 1), Finset.sum_range_succ _ L,
    ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
  refine Finset.sum_congr rfl fun l hl => ?_
  have := Finset.mem_range.1 hl
  by_cases h : l + 1 < L
  · rw [emb_bond h, ite_eq_left (by omega)]
  · rw [bond_of_ge (by omega), emb_zero, ite_eq_right (by omega)]

/-! ### The staggered charge in the long chain -/

/-- The charge of the first site of the long chain. -/
def firstCharge (q : Fin d → ℝ) : Op d (L + 2) :=
  diagonal fun w => ((q (w ⟨0, by omega⟩) : ℝ) : ℂ)

theorem altSum_stk_mid (q : Fin d → ℝ) (w : Config d (L + 2)) {n : ℕ} (hn : n ≤ L) :
    altSum q (stk w (n + 1)) = q (w ⟨0, by omega⟩) - altSum q (stk (mid w) n) := by
  rw [altSum_stk q w (show n + 1 ≤ L + 2 by omega), altSum_stk q (mid w) hn, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  have e0 : (if ((0 : Fin (L + 2)) : ℕ) < n + 1 then
      (-1 : ℝ) ^ ((0 : Fin (L + 2)) : ℕ) * q (w 0) else 0) = q (w ⟨0, by omega⟩) := by
    simp
  have eL : (if ((Fin.last L).succ : ℕ) < n + 1 then
      (-1 : ℝ) ^ ((Fin.last L).succ : ℕ) * q (w (Fin.last L).succ) else 0) = 0 := by
    rw [ite_eq_right]
    simp only [Fin.val_succ, Fin.val_last]
    omega
  rw [e0, eL, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ((j.castSucc.succ : Fin (L + 2)) : ℕ) = j.val + 1 := by simp
  have e2 : w j.castSucc.succ = mid w j := rfl
  rw [e1, e2]
  by_cases h : j.val < n
  · rw [ite_eq_left h, ite_eq_left (by omega), pow_succ]; ring
  · rw [ite_eq_right h, ite_eq_right (by omega), neg_zero]

/-- The staggered charge of the left half of the long chain is the charge of the first site minus
the staggered charge of the left half of the short chain. -/
theorem stagCharge_succ (q : Fin d → ℝ) {n : ℕ} (hn : n ≤ L) :
    (stagCharge q (n + 1) : Op d (L + 2)) = firstCharge q - emb (stagCharge q n : Op d L) := by
  rw [stagCharge_eq_diagonal q (show n + 1 ≤ L + 2 by omega), stagCharge_eq_diagonal q hn,
    emb_diagonal, firstCharge, Matrix.diagonal_sub]
  congr 1
  funext w
  rw [altSum_stk_mid q w hn]
  push_cast
  rfl

theorem bond_commute_firstCharge (q : Fin d → ℝ) {l : ℕ} (hl : 1 ≤ l) :
    Commute (bond l : Op d (L + 2)) (firstCharge q) := by
  by_cases h : l + 1 < L + 2
  · rw [bond_of_lt h]
    exact tl_commute_diagonal _ _ _ fun w w' _ _ h3 => by
      rw [h3 ⟨0, by omega⟩ (by fin_omega) (by fin_omega)]
  · rw [bond_of_ge (by omega)]; exact Commute.zero_left _

/-- The variance of the transferred charge of the chain of `2n` sites is the variance in the chain
of `2n + 2` sites for the dynamics without the two extreme bonds. -/
theorem tlVar_eq_window (q : Fin d → ℝ) (m : ℕ) (t : ℝ) {M : ℕ} (hM : M = 2 * (m + 2) + 2) :
    tlVar q (m + 2) t = hs (evo (win (m + 1) (m + 3) m : Op d M) t (stagCharge q (m + 3)) -
      stagCharge q (m + 3)) / (d : ℝ) ^ M := by
  subst hM
  have hW : (win (m + 1) (m + 3) m : Op d (2 * (m + 2) + 2)) = emb (tlH d (2 * (m + 2))) :=
    (emb_tlH rfl (by omega)).symm
  have hF : Commute (win (m + 1) (m + 3) m : Op d (2 * (m + 2) + 2)) (firstCharge q) :=
    win_commute_of fun l h1 _ => bond_commute_firstCharge q (by omega)
  have hQ : (stagCharge q (m + 3) : Op d (2 * (m + 2) + 2)) =
      firstCharge q - emb (stagCharge q (m + 2) : Op d (2 * (m + 2))) :=
    stagCharge_succ q (by omega)
  have e : evo (win (m + 1) (m + 3) m : Op d (2 * (m + 2) + 2)) t (stagCharge q (m + 3)) -
      stagCharge q (m + 3) = -emb (evo (tlH d (2 * (m + 2))) t (stagCharge q (m + 2)) -
        stagCharge q (m + 2)) := by
    rw [hQ, evo_sub, evo_of_commute hF, hW, emb_sub, emb_evo]
    abel
  rw [e, hs_neg, hs_emb, tlVar, pow_add]
  by_cases h0 : (d : ℝ) = 0
  · rw [h0]; simp
  · field_simp

/-! ### The effect of truncating the dynamics on the transferred charge -/

section Duhamel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two dynamics with the same current `i[H, Q] = i[W, Q]` whose evolutions of this current differ
by at most `C` up to time `|t|` move `Q` to operators at distance at most `C |t|`. -/
theorem norm_evo_sub_evo_le {H W Q : Matrix ι ι ℂ} (hJ : H * Q - Q * H = W * Q - Q * W)
    {C t : ℝ} (hC : ∀ s, |s| ≤ |t| → ‖evo H s (Complex.I • (H * Q - Q * H)) -
      evo W s (Complex.I • (H * Q - Q * H))‖ ≤ C) :
    ‖evo H t Q - evo W t Q‖ ≤ C * |t| := by
  set Z := evo H t Q - evo W t Q with hZ
  set J := Complex.I • (H * Q - Q * H) with hJdef
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  let g : ℝ → ℝ := fun s => (trace (evo H s Q * Zᴴ)).re - (trace (evo W s Q * Zᴴ)).re
  have hg : ∀ s, HasDerivAt g
      ((trace (evo H s J * Zᴴ)).re - (trace (evo W s J * Zᴴ)).re) s := by
    intro s
    have h1 := hasDerivAt_re_trace_mul (hasDerivAt_evo H Q s) Zᴴ
    have h2 := hasDerivAt_re_trace_mul (hasDerivAt_evo W Q s) Zᴴ
    rw [← hJ] at h2
    exact h1.sub h2
  have hbound : ∀ s ∈ Set.Icc (-|t|) |t|,
      ‖(trace (evo H s J * Zᴴ)).re - (trace (evo W s J * Zᴴ)).re‖ ≤ ‖Z‖ * C := by
    intro s hs
    rw [← Complex.sub_re, ← trace_sub, ← Matrix.sub_mul, trace_mul_comm, Real.norm_eq_abs]
    exact (abs_re_trace_le Z _).trans
      (mul_le_mul_of_nonneg_left (hC s (abs_le.2 hs)) (norm_nonneg _))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (s := Set.Icc (-|t|) |t|) (x := 0) (y := t)
    (fun x _ => (hg x).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.mem_Icc.2 ⟨by linarith [abs_nonneg t], abs_nonneg t⟩)
    (Set.mem_Icc.2 ⟨neg_abs_le t, le_abs_self t⟩)
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : g t = ‖Z‖ ^ 2 := by
    show (trace (evo H t Q * Zᴴ)).re - (trace (evo W t Q * Zᴴ)).re = ‖Z‖ ^ 2
    rw [← Complex.sub_re, ← trace_sub, ← Matrix.sub_mul, trace_mul_comm, frobenius_sq]
    rfl
  rw [hg0, hgt, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hmv
  rcases eq_or_lt_of_le (norm_nonneg Z) with h0 | hpos
  · rw [← h0]; exact mul_nonneg hC0 (abs_nonneg t)
  · have : ‖Z‖ * ‖Z‖ ≤ ‖Z‖ * (C * |t|) := by nlinarith
    exact le_of_mul_le_mul_left this hpos

end Duhamel

theorem bond_commute_stagCharge (q : Fin d → ℝ) {l c : ℕ} (hc : c ≤ L) (h : c ≠ l + 1) :
    Commute (bond l : Op d L) (stagCharge q c) := by
  rw [stagCharge_eq_diagonal q hc]
  exact bond_commute_diagonal_stk (fun s => ((altSum q s : ℝ) : ℂ)) h

/-- The charge of the left half changes only through the bond at the cut. -/
theorem win_mul_stagCharge_sub (q : Fin d → ℝ) {j a b r : ℕ} (hj : j + 2 ≤ L)
    (hwin : a ≤ j + 1 + r ∧ j + 1 ≤ b + r) :
    (win a b r : Op d L) * stagCharge q (j + 2) - stagCharge q (j + 2) * win a b r =
      bond (j + 1) * stagCharge q (j + 2) - stagCharge q (j + 2) * bond (j + 1) := by
  unfold win
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (j + 1)]
  · rw [ite_eq_left hwin]
  · intro l _ hne
    split_ifs
    · exact sub_eq_zero.2 (bond_commute_stagCharge q hj (by omega)).eq
    · simp
  · intro hnot
    exact absurd (Finset.mem_range.2 (by omega)) hnot

theorem avg_site_sq (hd : 0 < d) (q : Fin d → ℝ) (i : Fin L) :
    avg (fun w : Config d L => q (w i) ^ 2) = chi q := by
  rw [avg_update hd i]
  simp only [Function.update_self]
  exact avg_const hd _

/-- The norm of the current through the cut. -/
theorem norm_current_le (q : Fin d → ℝ) {j : ℕ} (hj : j + 3 ≤ L) :
    ‖Complex.I • ((bond (j + 1) : Op d L) * stagCharge q (j + 2) -
      stagCharge q (j + 2) * bond (j + 1))‖ ≤ 2 * d * √(chi q * (d : ℝ) ^ L) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : IsEmpty (Config 0 L) := ⟨fun w => (w ⟨0, by omega⟩).elim0⟩
    rw [show (Complex.I • ((bond (j + 1) : Op 0 L) * stagCharge q (j + 2) -
      stagCharge q (j + 2) * bond (j + 1))) = 0 from Subsingleton.elim _ _]
    simp
  set Q : Op d L := stagCharge q (j + 2) with hQ
  set Q' : Op d L := stagCharge q (j + 3) with hQ'
  have hc : Commute (bond (j + 1) : Op d L) Q' := bond_commute_stagCharge q hj (by omega)
  have e : (bond (j + 1) : Op d L) * Q - Q * bond (j + 1) =
      bond (j + 1) * (Q - Q') - (Q - Q') * bond (j + 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hc.eq]; abel
  rw [norm_I_smul, e]
  refine (norm_bond_commutator_le (j + 1) (Q - Q')).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [frobenius_eq_sqrt]
  refine Real.sqrt_le_sqrt (le_of_eq ?_)
  have hdiag : Q - Q' = diagonal fun w : Config d L =>
      (((altSum q (stk w (j + 2)) - altSum q (stk w (j + 3)) : ℝ)) : ℂ) := by
    rw [hQ, hQ', stagCharge_eq_diagonal q (show j + 2 ≤ L by omega), stagCharge_eq_diagonal q hj,
      Matrix.diagonal_sub]
    congr 1
    funext w
    push_cast
    rfl
  rw [hdiag, hs_eq_sum]
  have hterm : ∀ w : Config d L, ∑ w', ‖(diagonal fun w : Config d L =>
      (((altSum q (stk w (j + 2)) - altSum q (stk w (j + 3)) : ℝ)) : ℂ)) w w'‖ ^ 2 =
      q (w ⟨j + 2, by omega⟩) ^ 2 := by
    intro w
    rw [Finset.sum_eq_single w (fun w' _ h => by rw [diagonal_apply_ne _ h.symm]; simp)
      (fun h => absurd (Finset.mem_univ w) h), diagonal_apply_eq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, show j + 3 = j + 2 + 1 by ring, stk_succ w (show j + 2 < L by omega),
      altSum_push]
    have hpow : ((-1 : ℝ) ^ (stk w (j + 2)).length) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    ring_nf
    ring_nf at hpow
    rw [hpow]; ring
  rw [Finset.sum_congr rfl fun w _ => hterm w]
  have := avg_site_sq (L := L) hd q ⟨j + 2, by omega⟩
  unfold avg at this
  rw [← this, div_mul_cancel₀]
  positivity

/-- Truncating the dynamics to the bonds at distance at most `r` from the cut changes the
transferred charge by an exponentially small amount (eq:singlet-LR). -/
theorem window_compare (q : Fin d → ℝ) {j r : ℕ} (hj : j + 3 ≤ L) (hr : r ≤ L) (t : ℝ) :
    ‖evo (tlH d L) t (stagCharge q (j + 2)) - evo (win j (j + 2) r : Op d L) t (stagCharge q (j + 2))‖ ≤
      2 * d * √(chi q * (d : ℝ) ^ L) * Real.exp (40 * d * |t|) / 4 ^ (r + 1) * |t| := by
  set Q : Op d L := stagCharge q (j + 2) with hQ
  have hH : (tlH d L) = (win j (j + 2) L : Op d L) := (win_eq_tlH (by omega) (by omega)).symm
  have h1 := win_mul_stagCharge_sub (L := L) q (j := j) (a := j) (b := j + 2) (r := L) (by omega)
    ⟨by omega, by omega⟩
  have h2 := win_mul_stagCharge_sub (L := L) q (j := j) (a := j) (b := j + 2) (r := r) (by omega)
    ⟨by omega, by omega⟩
  rw [hH]
  refine norm_evo_sub_evo_le (h1.trans h2.symm) fun s hs => ?_
  rw [h1]
  have hA : ∀ l, (l < j ∨ j + 2 < l) → Commute (bond l : Op d L)
      (Complex.I • ((bond (j + 1) : Op d L) * Q - Q * bond (j + 1))) := by
    intro l hl
    have c1 : Commute (bond l : Op d L) (bond (j + 1)) := bond_commute' (by omega)
    have c2 : Commute (bond l : Op d L) Q := bond_commute_stagCharge q (by omega) (by omega)
    exact ((c1.mul_right c2).sub_right (c2.mul_right c1)).smul_right _
  have h3 := lr_window (show j ≤ j + 2 by omega) hA hr s
  have e : ((2 * d * (j + 2 - j + 3) : ℕ) : ℝ) = 10 * d := by
    rw [show j + 2 - j + 3 = 5 by omega]; push_cast; ring
  rw [e] at h3
  refine h3.trans ?_
  have h4 := norm_current_le (L := L) q hj
  have h5 : Real.exp (4 * (10 * (d : ℝ)) * |s|) ≤ Real.exp (40 * d * |t|) := by
    apply Real.exp_le_exp.2
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  exact div_le_div_of_nonneg_right
    (mul_le_mul h4 h5 (Real.exp_pos _).le (by positivity)) (by positivity)

/-! ### The variances of consecutive chains -/

/-- The square roots of the variances of the transferred charge for the chains of `2n` and
`2n + 2` sites differ by an exponentially small amount. -/
theorem sqrt_tlVar_step (q : Fin d → ℝ) (m : ℕ) (t : ℝ) :
    |√(tlVar q (m + 3) t) - √(tlVar q (m + 2) t)| ≤
      2 * d * √(chi q) * Real.exp (40 * d * |t|) / 4 ^ (m + 1) * |t| := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp [tlVar]
  have hD : (0 : ℝ) < (d : ℝ) ^ (2 * (m + 3)) := by positivity
  set Q : Op d (2 * (m + 3)) := stagCharge q (m + 3) with hQ
  set X : Op d (2 * (m + 3)) := evo (tlH d (2 * (m + 3))) t Q - Q with hX
  set Y : Op d (2 * (m + 3)) := evo (win (m + 1) (m + 3) m) t Q - Q with hY
  have e1 : tlVar q (m + 3) t = hs X / (d : ℝ) ^ (2 * (m + 3)) := rfl
  have e2 : tlVar q (m + 2) t = hs Y / (d : ℝ) ^ (2 * (m + 3)) :=
    tlVar_eq_window q m t (by ring)
  have hsq : ∀ A : Op d (2 * (m + 3)), √(hs A / (d : ℝ) ^ (2 * (m + 3))) =
      ‖A‖ / √((d : ℝ) ^ (2 * (m + 3))) := by
    intro A
    rw [Real.sqrt_div (hs_nonneg A), frobenius_eq_sqrt]
  have hc := window_compare (L := 2 * (m + 3)) q (j := m + 1) (r := m) (by omega) (by omega) t
  have hXY : X - Y = evo (tlH d (2 * (m + 3))) t Q - evo (win (m + 1) (m + 3) m) t Q := by
    rw [hX, hY]; abel
  have hc' : ‖X - Y‖ ≤ 2 * d * √(chi q * (d : ℝ) ^ (2 * (m + 3))) *
      Real.exp (40 * d * |t|) / 4 ^ (m + 1) * |t| := by
    rw [hXY]; exact hc
  rw [e1, e2, hsq, hsq, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.2 hD)]
  refine ((abs_norm_sub_norm_le X Y).trans hc').trans (le_of_eq ?_)
  rw [Real.sqrt_mul (chi_nonneg q)]
  ring

end Kpz.Singlet
