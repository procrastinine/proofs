import Kpz.Setting.SwapLiouville

/-!
# A general Hermitian nearest-neighbour bond on the word space

thm:lax-family runs Part I for a chain with site `V = ℂ^d` and a Hermitian,
nearest-neighbour bond `h` on `V ⊗ V` (setting of sec:groups-axioms). The word space
`ℋ = ℓ²(words)` of `Kpz/Setting/Basic.lean` (sec:setting) is already defined for every site
dimension `d`; only the bond is specific to the permutation chain in `Kpz/Setting/SwapBond.lean`. This
file replaces the swap by an arbitrary Hermitian two-site operator.

* `fL_conjTranspose_mul`: the Weyl letters are unitary.
* `tp2 A B = A ⊗ B` on two sites, `complete_two`: every two-site operator is
  `Σ_v ⟨f_v, M⟩ f_{v_0} ⊗ f_{v_1}`; `wn M = Σ_v |⟨f_v, M⟩|` (a Weyl `ℓ¹` norm).
* `padL_tp2`, `padL_conjTranspose`, `comm_padL`, `padL_comm_of`, `padL_padL`: the two-site
  operator placed on two adjacent sites of a frame (`Kpz.Rows.padL`) is a `*`-map, commutes with
  the matrix units of the other sites and with every matrix commuting with the matrix units of
  its two sites, and is compatible with enlarging the frame.
* `norm_emb_padL_mul_le`, `norm_emb_mul_padL_le`: multiplication by the placed operator has
  norm at most `wn M` for the normalized Hilbert–Schmidt norm.
* `Bond d`: a Hermitian two-site operator `h` with a bound `M ≥ 1` on multiplication by the
  placed operator; `Bond.ofHerm h` takes `M = 1 + wn h`.
* `bondF`, `HZ`, `Kb`, `KΛ`: the bond `h_{X,X+1}`, the interval Hamiltonian and the
  finite-volume Liouvillian `K_Λ = E_Λ [H_Λ, E_Λ ·]` in the frame `[b, b+L)`, with the properties
  of `Kpz/Setting/SwapBond.lean`: `KΛ_symm`, `KΛ_frame`, `KΛ_mem_grow`, and lem:K(ii) in the `ℋ` norm,
  `norm_KΛ_pow_le`: `‖K_Λ^n v‖ ≤ (2M)^n (r+n)!/r! ‖v‖` for `v ∈ ℋ_{[a,a+r)}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Finset Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Rows

variable {d : ℕ} [NeZero d]

/-! ### Unitary letters and two-site products -/

/-- The Weyl letters are unitary. -/
lemma fL_conjTranspose_mul (a : Lt d) : (fL a)ᴴ * fL a = 1 := by
  ext j k
  simp only [Matrix.mul_apply, conjTranspose_apply, fL_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (j + a.1)]
  · rw [if_pos rfl]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, if_pos rfl, star_pow, ← mul_pow, star_om_mul, one_pow]
    · rw [if_neg (fun h => hjk (add_right_cancel h)), mul_zero, if_neg hjk]
  · intro i _ hi; rw [if_neg hi]; simp
  · simp

lemma fL_mul_conjTranspose (a : Lt d) : fL a * (fL a)ᴴ = 1 :=
  mul_eq_one_comm.mp (fL_conjTranspose_mul a)

lemma unitary_mul_left {α : Type*} [Fintype α] [DecidableEq α] {P Q : Matrix α α ℂ}
    (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) : (P * Q)ᴴ * (P * Q) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul, hQ]

lemma loc_unitary {r : ℕ} (j : Fin r) {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ * A = 1) :
    (loc j A)ᴴ * loc j A = 1 := by
  rw [conjTranspose_loc, loc_mul_loc, hA, loc_one]

/-- `A ⊗ B` on the two sites `0, 1`. -/
def tp2 (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Cfg d 2) (Cfg d 2) ℂ := loc 0 A * loc 1 B

lemma Fv_two (v : Fin 2 → Lt d) : Fv v = tp2 (fL (v 0)) (fL (v 1)) := by
  unfold Fv tp2
  rw [← tpv_update_one, ← tpv_update_one, tpv_mul]
  congr 1; funext i; fin_cases i <;> simp [Function.update]

/-- Every two-site operator is a combination of products of Weyl letters. -/
lemma complete_two (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) :
    M = ∑ v : Fin 2 → Lt d, cf v M • tp2 (fL (v 0)) (fL (v 1)) := by
  conv_lhs => rw [← complete M]
  simp_rw [Fv_two]

lemma tp2_conjTranspose (A B : Matrix (Fin d) (Fin d) ℂ) : (tp2 A B)ᴴ = tp2 Aᴴ Bᴴ := by
  unfold tp2
  rw [conjTranspose_mul, conjTranspose_loc, conjTranspose_loc, loc_comm (by decide)]

/-- The Weyl `ℓ¹` norm `Σ_v |⟨f_v, M⟩|` of a two-site operator. -/
def wn (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) : ℝ := ∑ v : Fin 2 → Lt d, ‖cf v M‖

lemma wn_nonneg (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) : 0 ≤ wn M :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-! ### A two-site operator placed in a frame -/

lemma padL_tp2 {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    padL d b L o 2 (tp2 A B) = loc ⟨o, by omega⟩ A * loc ⟨o + 1, by omega⟩ B := by
  unfold tp2
  rw [padL_mul hL, padL_loc hL b 0 ⟨o, by omega⟩ (by simp) A,
    padL_loc hL b 1 ⟨o + 1, by omega⟩ (by simp) B]

lemma loc2_conjTranspose {L o : ℕ} (hL : o + 2 ≤ L) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (loc (⟨o, by omega⟩ : Fin L) A * loc ⟨o + 1, by omega⟩ B)ᴴ
      = loc (⟨o, by omega⟩ : Fin L) Aᴴ * loc ⟨o + 1, by omega⟩ Bᴴ := by
  rw [conjTranspose_mul, conjTranspose_loc, conjTranspose_loc,
    loc_comm (fin_ne_succ' (by omega)).symm]

/-- The placed operator of `Mᴴ` is the adjoint of the placed operator of `M`. -/
lemma padL_conjTranspose {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) :
    padL d b L o 2 Mᴴ = (padL d b L o 2 M)ᴴ := by
  conv_lhs => rw [complete_two M]
  conv_rhs => rw [complete_two M]
  simp only [conjTranspose_sum, conjTranspose_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [tp2_conjTranspose, padL_tp2 hL, padL_tp2 hL, loc2_conjTranspose hL]

/-- The placed operator commutes with the matrix units of every other site. -/
lemma comm_padL {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (M : Matrix (Cfg d 2) (Cfg d 2) ℂ)
    (i : Fin L) (h1 : (i : ℕ) ≠ o) (h2 : (i : ℕ) ≠ o + 1) :
    (siteMU i).Comm (padL d b L o 2 M) := by
  rw [complete_two M, map_sum]
  refine (siteMU i).comm_sum _ fun v _ => ?_
  rw [map_smul, padL_tp2 hL]
  exact (siteMU i).comm_smul _ ((siteMU i).comm_mul
    (comm_loc_of_ne (fun h => h1 (congrArg Fin.val h).symm) _)
    (comm_loc_of_ne (fun h => h2 (congrArg Fin.val h).symm) _))

/-- A matrix that commutes with the matrix units of the two sites commutes with the placed
operator. -/
lemma padL_comm_of {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (M : Matrix (Cfg d 2) (Cfg d 2) ℂ)
    {x : Matrix (Cfg d L) (Cfg d L) ℂ} (h0 : (siteMU (⟨o, by omega⟩ : Fin L)).Comm x)
    (h1 : (siteMU (⟨o + 1, by omega⟩ : Fin L)).Comm x) :
    padL d b L o 2 M * x = x * padL d b L o 2 M := by
  rw [complete_two M, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, padL_tp2 hL, smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [Matrix.mul_assoc, ← comm_loc_iff _ h1, ← Matrix.mul_assoc, ← comm_loc_iff _ h0,
    Matrix.mul_assoc]

/-- Placing in a frame and then in a larger frame is placing in the larger frame. -/
lemma padL_padL {L L' o o' : ℕ} (hL : o + L' ≤ L) (hL' : o' + 2 ≤ L') (b : ℤ)
    (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) :
    padL d b L o L' (padL d (b + o) L' o' 2 M) = padL d b L (o + o') 2 M := by
  rw [padL_apply, padL_apply, emb_toMat, padL_apply,
    EL_of_mem (HL_mono (Iv_subset (by omega) (by push_cast; omega)) (emb_mem _ M))]
  congr 2; push_cast; ring

/-- Multiplication by a placed operator has norm at most `wn M`. -/
theorem norm_emb_padL_mul_le {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (M : Matrix (Cfg d 2) (Cfg d 2) ℂ)
    (Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    ‖emb b L (padL d b L o 2 M * Y)‖ ≤ wn M * ‖emb b L Y‖ := by
  conv_lhs => rw [complete_two M]
  rw [map_sum, Finset.sum_mul, emb_sum, wn, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [map_smul, smul_mul_assoc, emb_smul, norm_smul, padL_tp2 hL,
    norm_emb_mul_left b (unitary_mul_left (loc_unitary _ (fL_conjTranspose_mul _))
      (loc_unitary _ (fL_conjTranspose_mul _)))]

theorem norm_emb_mul_padL_le {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (M : Matrix (Cfg d 2) (Cfg d 2) ℂ)
    (Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    ‖emb b L (Y * padL d b L o 2 M)‖ ≤ wn M * ‖emb b L Y‖ := by
  conv_lhs => rw [complete_two M]
  rw [map_sum, Finset.mul_sum, emb_sum, wn, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [map_smul, mul_smul_comm, emb_smul, norm_smul, padL_tp2 hL,
    norm_emb_mul_right b (mul_eq_one_comm.mp (unitary_mul_left
      (loc_unitary _ (fL_conjTranspose_mul _)) (loc_unitary _ (fL_conjTranspose_mul _))))]

/-! ### Bonds -/

/-- A Hermitian nearest-neighbour bond: a Hermitian operator `h` on two sites `(ℂ^d)^{⊗2}`
(setting of sec:groups-axioms, without the symmetry assumptions), with a constant `M ≥ 1`
bounding multiplication by `h` placed on two adjacent sites, on either side, in the normalized
Hilbert–Schmidt norm. `2M` bounds every bond commutator (`norm_Kb_le`). `Bond.ofHerm` takes
`M = 1 + wn h`; a unitary bond such as the swap has `M = 1`. -/
structure Bond (d : ℕ) [NeZero d] where
  h : Matrix (Cfg d 2) (Cfg d 2) ℂ
  herm : hᴴ = h
  M : ℝ
  one_le_M : 1 ≤ M
  norm_mul_le : ∀ {L o : ℕ} (_ : o + 2 ≤ L) (b : ℤ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ),
    ‖emb b L (padL d b L o 2 h * Y)‖ ≤ M * ‖emb b L Y‖
  norm_mul_le' : ∀ {L o : ℕ} (_ : o + 2 ≤ L) (b : ℤ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ),
    ‖emb b L (Y * padL d b L o 2 h)‖ ≤ M * ‖emb b L Y‖

namespace Bond

/-- The bond of a Hermitian two-site operator `h`, with `M = 1 + wn h`. -/
def ofHerm (h : Matrix (Cfg d 2) (Cfg d 2) ℂ) (herm : hᴴ = h) : Bond d where
  h := h
  herm := herm
  M := 1 + wn h
  one_le_M := by linarith [wn_nonneg h]
  norm_mul_le hL b Y := (norm_emb_padL_mul_le hL b h Y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  norm_mul_le' hL b Y := (norm_emb_mul_padL_le hL b h Y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

variable (B : Bond d)

lemma M_pos : 0 < B.M := lt_of_lt_of_le one_pos B.one_le_M

/-- `h_{X,X+1}` in the frame `[b, b+L)`; `0` if the bond is not inside the frame. -/
def bondF (b : ℤ) (L : ℕ) (X : ℤ) : Matrix (Cfg d L) (Cfg d L) ℂ :=
  if hX : b ≤ X ∧ X + 1 < b + L then padL d b L (X - b).toNat 2 B.h else 0

lemma bondF_conjTranspose (b : ℤ) (L : ℕ) (X : ℤ) : (B.bondF b L X)ᴴ = B.bondF b L X := by
  unfold bondF
  split_ifs with hX
  · rw [← padL_conjTranspose (by omega), B.herm]
  · exact conjTranspose_zero

lemma comm_bondF (b : ℤ) {L : ℕ} (X : ℤ) (i : Fin L) (h1 : b + (i : ℤ) ≠ X)
    (h2 : b + (i : ℤ) ≠ X + 1) : (siteMU i).Comm (B.bondF b L X) := by
  unfold bondF
  split_ifs with hX
  · exact comm_padL (by omega) b B.h i (by omega) (by omega)
  · exact comm_zero i

/-- The bond commutes with every matrix that commutes with the matrix units of its two sites. -/
lemma bondF_comm_of {b : ℤ} {L : ℕ} {X : ℤ} (hX : b ≤ X ∧ X + 1 < b + L)
    {x : Matrix (Cfg d L) (Cfg d L) ℂ}
    (h0 : (siteMU (⟨(X - b).toNat, by omega⟩ : Fin L)).Comm x)
    (h1 : (siteMU (⟨(X - b).toNat + 1, by omega⟩ : Fin L)).Comm x) :
    B.bondF b L X * x = x * B.bondF b L X := by
  unfold bondF
  rw [dif_pos hX]
  exact padL_comm_of (by omega) b B.h h0 h1

lemma norm_emb_bondF_mul_le (b : ℤ) (L : ℕ) (X : ℤ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    ‖emb b L (B.bondF b L X * Y)‖ ≤ B.M * ‖emb b L Y‖ := by
  unfold bondF
  split_ifs with hX
  · exact B.norm_mul_le (by omega) b Y
  · rw [Matrix.zero_mul, emb_zero, norm_zero]
    exact mul_nonneg B.M_pos.le (norm_nonneg _)

lemma norm_emb_mul_bondF_le (b : ℤ) (L : ℕ) (X : ℤ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    ‖emb b L (Y * B.bondF b L X)‖ ≤ B.M * ‖emb b L Y‖ := by
  unfold bondF
  split_ifs with hX
  · exact B.norm_mul_le' (by omega) b Y
  · rw [Matrix.mul_zero, emb_zero, norm_zero]
    exact mul_nonneg B.M_pos.le (norm_nonneg _)

/-- The interval Hamiltonian `H_Λ = Σ_X h_{X,X+1}` in the frame `[b, b+L)`. -/
def HZ (b : ℤ) (L : ℕ) : Matrix (Cfg d L) (Cfg d L) ℂ :=
  ∑ X ∈ Finset.Ico b (b + L), B.bondF b L X

lemma HZ_conjTranspose (b : ℤ) (L : ℕ) : (B.HZ b L)ᴴ = B.HZ b L := by
  unfold HZ; rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun X _ => B.bondF_conjTranspose b L X

lemma padL_shift (b n : ℤ) (L o r : ℕ) (M : Matrix (Cfg d r) (Cfg d r) ℂ) :
    padL d (b + n) L o r M = padL d b L o r M := by
  rw [padL_apply, padL_apply, show b + n + (o : ℤ) = b + o + n by ring, ← Sh_emb, toMat_Sh]

lemma bondF_shift (b n : ℤ) (L : ℕ) (X : ℤ) : B.bondF (b + n) L (X + n) = B.bondF b L X := by
  unfold bondF
  by_cases hX : b ≤ X ∧ X + 1 < b + L
  · rw [dif_pos (by constructor <;> omega), dif_pos hX, show X + n - (b + n) = X - b by ring,
      padL_shift]
  · rw [dif_neg (by omega), dif_neg hX]

/-- The interval Hamiltonian is the same in every translate of the frame. -/
lemma HZ_shift (b n : ℤ) (L : ℕ) : B.HZ (b + n) L = B.HZ b L := by
  unfold HZ
  have e : (Finset.Ico b (b + L)).map (addRightEmbedding n) = Finset.Ico (b + n) (b + n + L) := by
    rw [Finset.map_add_right_Ico]; congr 1; ring
  rw [← e, Finset.sum_map]
  exact Finset.sum_congr rfl fun X _ => B.bondF_shift b n L X

/-! ### The bond commutator -/

/-- `[h_{X,X+1}, v]` computed in the frame `[b, b+L)`. -/
def Kb (b : ℤ) (L : ℕ) (X : ℤ) (v : Hs d) : Hs d :=
  emb b L (B.bondF b L X * toMat b L v - toMat b L v * B.bondF b L X)

lemma Kb_add (b : ℤ) (L : ℕ) (X : ℤ) (v v' : Hs d) :
    B.Kb b L X (v + v') = B.Kb b L X v + B.Kb b L X v' := by
  unfold Kb; rw [← emb_add, toMat_add]; congr 1; noncomm_ring

lemma Kb_smul (b : ℤ) (L : ℕ) (X : ℤ) (c : ℂ) (v : Hs d) :
    B.Kb b L X (c • v) = c • B.Kb b L X v := by
  unfold Kb; rw [← emb_smul, toMat_smul]; congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The bond commutator vanishes on vectors that do not meet the bond. -/
lemma Kb_eq_zero {Λ : Set ℤ} {v : Hs d} (hv : v ∈ HL Λ) (b : ℤ) (L : ℕ) {X : ℤ} (h1 : X ∉ Λ)
    (h2 : X + 1 ∉ Λ) : B.Kb b L X v = 0 := by
  unfold Kb
  by_cases h : b ≤ X ∧ X + 1 < b + L
  · have e1 : b + (((X - b).toNat : ℕ) : ℤ) = X := by omega
    have e2 : b + (((X - b).toNat + 1 : ℕ) : ℤ) = X + 1 := by push_cast; omega
    have c1 := comm_toMat hv b (⟨(X - b).toNat, by omega⟩ : Fin L) (by simp only; rw [e1]; exact h1)
    have c2 := comm_toMat hv b (⟨(X - b).toNat + 1, by omega⟩ : Fin L)
      (by simp only; rw [e2]; exact h2)
    rw [B.bondF_comm_of h c1 c2, sub_self, emb_zero]
  · unfold bondF; rw [dif_neg h, Matrix.zero_mul, Matrix.mul_zero, sub_self, emb_zero]

lemma Kb_eq_zero_of_not_frame {b : ℤ} {L : ℕ} {X : ℤ} (h : ¬ (b ≤ X ∧ X + 1 < b + L))
    (v : Hs d) : B.Kb b L X v = 0 := by
  unfold Kb bondF
  rw [dif_neg h, Matrix.zero_mul, Matrix.mul_zero, sub_self, emb_zero]

lemma norm_Kb_le (b : ℤ) (L : ℕ) (X : ℤ) (v : Hs d) : ‖B.Kb b L X v‖ ≤ 2 * B.M * ‖v‖ := by
  unfold Kb
  rw [emb_sub]
  refine (norm_sub_le _ _).trans ?_
  have h1 := B.norm_emb_bondF_mul_le b L X (toMat b L v)
  have h2 := B.norm_emb_mul_bondF_le b L X (toMat b L v)
  have h3 := norm_emb_toMat_le b L v
  have hM := B.M_pos
  nlinarith

/-- The bond commutator enlarges the support at most by the bond. -/
lemma Kb_mem {Λ : Set ℤ} {v : Hs d} (hv : v ∈ HL Λ) (b : ℤ) (L : ℕ) (X : ℤ) :
    B.Kb b L X v ∈ HL (Λ ∪ {X, X + 1}) := by
  unfold Kb
  refine emb_mem_of_comm b _ fun i hi => ?_
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi
  have c1 := comm_toMat hv b i hi.1
  have c2 := B.comm_bondF b X i hi.2.1 hi.2.2
  exact (siteMU i).comm_sub ((siteMU i).comm_mul c2 c1) ((siteMU i).comm_mul c1 c2)

/-- The bond commutator does not depend on the frame. -/
lemma Kb_frame {b b' : ℤ} {L L' : ℕ} {v : Hs d} (hv : v ∈ HL (Iv b' L')) (hb : b ≤ b')
    (hL : b' + L' ≤ b + L) {X : ℤ} (hX : b' ≤ X ∧ X + 1 < b' + L') :
    B.Kb b L X v = B.Kb b' L' X v := by
  obtain ⟨o, rfl⟩ : ∃ o : ℕ, b' = b + o := ⟨(b' - b).toNat, by omega⟩
  have hoL : o + L' ≤ L := by omega
  have hY : toMat b L v = padL d b L o L' (toMat (b + o) L' v) := by
    rw [padL_apply, emb_eq_of_mem hv]
  have hB : B.bondF b L X = padL d b L o L' (B.bondF (b + o) L' X) := by
    have e : o + (X - (b + (o : ℤ))).toNat = (X - b).toNat := by omega
    unfold bondF
    rw [dif_pos (by constructor <;> omega), dif_pos hX, padL_padL hoL (by omega), e]
  unfold Kb
  rw [hY, hB, ← padL_mul hoL, ← padL_mul hoL, ← map_sub, emb_padL hoL]

/-! ### The finite-volume Liouvillian -/

/-- `K_Λ v = Σ_{bonds of Λ} [h_{X,X+1}, v]` in the frame `Λ = [b, b+L)`. -/
def KΛfun (b : ℤ) (L : ℕ) (v : Hs d) : Hs d := ∑ X ∈ Finset.Ico b (b + L), B.Kb b L X v

/-- `K_Λ = E_Λ [H_Λ, E_Λ ·]`, a bounded operator on `ℋ`. -/
def KΛ (b : ℤ) (L : ℕ) : Hs d →L[ℂ] Hs d :=
  LinearMap.mkContinuous
    { toFun := B.KΛfun b L
      map_add' := fun v v' => by
        unfold KΛfun; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun X _ => B.Kb_add b L X v v'
      map_smul' := fun c v => by
        unfold KΛfun; rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun X _ => B.Kb_smul b L X c v }
    (2 * B.M * L) (fun v => by
      show ‖B.KΛfun b L v‖ ≤ 2 * B.M * L * ‖v‖
      unfold KΛfun
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * B.M * ‖v‖)
        fun X _ => B.norm_Kb_le b L X v).trans ?_
      rw [Int.card_Ico, nsmul_eq_mul]
      have : ((b + L - b).toNat : ℝ) = L := by
        rw [show b + (L : ℤ) - b = L by ring, Int.toNat_natCast]
      rw [this]; linarith)

lemma KΛ_apply (b : ℤ) (L : ℕ) (v : Hs d) :
    B.KΛ b L v = ∑ X ∈ Finset.Ico b (b + L), B.Kb b L X v := rfl

/-- `K_Λ v = [H_Λ, v]` in the frame. -/
lemma KΛ_eq_emb (b : ℤ) (L : ℕ) (v : Hs d) :
    B.KΛ b L v = emb b L (B.HZ b L * toMat b L v - toMat b L v * B.HZ b L) := by
  rw [KΛ_apply]
  unfold HZ Kb
  rw [← emb_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

lemma KΛ_emb (b : ℤ) (L : ℕ) (Y : Matrix (Cfg d L) (Cfg d L) ℂ) :
    B.KΛ b L (emb b L Y) = emb b L (B.HZ b L * Y - Y * B.HZ b L) := by
  rw [KΛ_eq_emb, toMat_emb]

lemma KΛ_mem (b : ℤ) (L : ℕ) (v : Hs d) : B.KΛ b L v ∈ HL (Iv b L) := by
  rw [KΛ_eq_emb]; exact emb_mem b _

/-- `K_Λ` is self-adjoint. -/
lemma KΛ_symm (b : ℤ) (L : ℕ) (v v' : Hs d) : ⟪B.KΛ b L v, v'⟫_ℂ = ⟪v, B.KΛ b L v'⟫_ℂ := by
  rw [KΛ_eq_emb, KΛ_eq_emb, inner_emb_left, inner_emb, ← inner_conj_symm v, inner_emb_left,
    inner_emb]
  show Kpz.Rows.Finite.pairK _ _ = star (Kpz.Rows.Finite.pairK _ _)
  rw [← Kpz.Rows.Finite.pairK_swap]
  unfold Kpz.Rows.Finite.pairK
  apply congrArg (fun z : ℂ => ((d : ℂ) ^ L)⁻¹ * z)
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, B.HZ_conjTranspose,
    Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    trace_mul_comm (B.HZ b L), Matrix.mul_assoc]

/-- On `ℋ_{[a,a+r)}`, `K_Λ` is the same for every frame containing `[a-1, a+r]`. -/
lemma KΛ_frame {a : ℤ} {r : ℕ} {v : Hs d} (hv : v ∈ HL (Iv a r)) {b : ℤ} {L : ℕ} (hb : b ≤ a - 1)
    (hL : a + r + 1 ≤ b + L) : B.KΛ b L v = B.KΛ (a - 1) (r + 2) v := by
  have hout : ∀ (b' : ℤ) (L' : ℕ) (X : ℤ), X ∉ Finset.Ico (a - 1) (a + r) →
      B.Kb b' L' X v = 0 := by
    intro b' L' X hX
    rw [Finset.mem_Ico] at hX
    refine B.Kb_eq_zero hv b' L' ?_ ?_ <;>
    · simp only [Iv, Set.mem_setOf_eq]; omega
  rw [KΛ_apply, KΛ_apply,
    sum_eq_of_zero (B := Finset.Ico (a - 1) (a + r)) (fun X _ hX => hout b L X hX)
      (fun X hX hX' => by rw [Finset.mem_Ico] at hX hX'; omega),
    sum_eq_of_zero (A := Finset.Ico (a - 1) (a - 1 + ((r + 2 : ℕ) : ℤ)))
      (B := Finset.Ico (a - 1) (a + r)) (fun X _ hX => hout _ _ X hX)
      (fun X hX hX' => by rw [Finset.mem_Ico] at hX hX'; push_cast at hX'; omega)]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Finset.mem_Ico] at hX
  exact B.Kb_frame (HL_mono (Iv_subset (by omega) (by push_cast; omega)) hv) hb
    (by push_cast; omega) (by constructor <;> omega)

/-- `K_Λ` maps `ℋ_{[a,a+r)}` into `ℋ_{[a-1,a+r]}`. -/
lemma KΛ_mem_grow {a : ℤ} {r : ℕ} {v : Hs d} (hv : v ∈ HL (Iv a r)) (b : ℤ) (L : ℕ) :
    B.KΛ b L v ∈ HL (Iv (a - 1) (r + 2)) := by
  rw [KΛ_apply]
  refine Submodule.sum_mem _ fun X _ => ?_
  by_cases hX : X ∈ Finset.Ico (a - 1) (a + r)
  · rw [Finset.mem_Ico] at hX
    refine HL_mono ?_ (B.Kb_mem hv b L X)
    intro x hx
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Iv, Set.mem_setOf_eq]
      at hx ⊢
    push_cast; omega
  · rw [Finset.mem_Ico] at hX
    rw [B.Kb_eq_zero hv b L (X := X) (by simp only [Iv, Set.mem_setOf_eq]; omega)
      (by simp only [Iv, Set.mem_setOf_eq]; omega)]
    exact zero_mem _

/-- **lem:K(ii)** in the `ℋ` norm, for every frame: `‖K_Λ^n v‖ ≤ (2M)^n (r+n)!/r! ‖v‖` for
`v ∈ ℋ_{[a,a+r)}`. -/
theorem norm_KΛ_pow_le (b : ℤ) (L : ℕ) :
    ∀ (n : ℕ) (a : ℤ) (r : ℕ) (v : Hs d), v ∈ HL (Iv a r) →
      ‖(B.KΛ b L ^ n) v‖ ≤ (2 * B.M) ^ n * ((r + n).factorial / r.factorial : ℝ) * ‖v‖ := by
  intro n
  induction n with
  | zero =>
    intro a r v _
    have : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    simp [div_self this]
  | succ n ih =>
    intro a r v hv
    have hout : ∀ X, X ∉ Finset.Ico (a - 1) (a + r) → B.Kb b L X v = 0 := by
      intro X hX
      rw [Finset.mem_Ico] at hX
      refine B.Kb_eq_zero hv b L ?_ ?_ <;>
      · simp only [Iv, Set.mem_setOf_eq]; omega
    have hsum : B.KΛ b L v = ∑ X ∈ Finset.Ico (a - 1) (a + r), B.Kb b L X v := by
      rw [KΛ_apply]
      refine sum_eq_of_zero (fun X _ hX => hout X hX) (fun X _ hX => ?_)
      rw [Finset.mem_Ico] at hX
      exact B.Kb_eq_zero_of_not_frame (by omega) v
    have hterm : ∀ X ∈ Finset.Ico (a - 1) (a + r),
        ‖(B.KΛ b L ^ n) (B.Kb b L X v)‖
          ≤ (2 * B.M) ^ n * ((r + 1 + n).factorial / (r + 1).factorial : ℝ)
            * (2 * B.M * ‖v‖) := by
      intro X hX
      rw [Finset.mem_Ico] at hX
      have hm : B.Kb b L X v ∈ HL (Iv (if X = a - 1 then a - 1 else a) (r + 1)) := by
        by_cases hr : r = 0
        · subst hr
          rw [B.Kb_eq_zero hv b L (X := X) (by simp only [Iv, Set.mem_setOf_eq]; omega)
            (by simp only [Iv, Set.mem_setOf_eq]; omega)]
          exact zero_mem _
        refine HL_mono ?_ (B.Kb_mem hv b L X)
        intro x hx
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Iv, Set.mem_setOf_eq]
          at hx ⊢
        split_ifs with h <;> (push_cast; omega)
      refine (ih _ (r + 1) _ hm).trans ?_
      have hM := B.M_pos
      exact mul_le_mul_of_nonneg_left (B.norm_Kb_le b L X v) (by positivity)
    rw [pow_succ, ContinuousLinearMap.mul_apply, hsum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans (le_of_eq ?_)
    rw [Int.card_Ico, nsmul_eq_mul]
    have hc : ((a + r - (a - 1)).toNat : ℝ) = r + 1 := by
      rw [show a + (r : ℤ) - (a - 1) = ((r + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      push_cast; ring
    have h1 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have h2 : ((r + 1).factorial : ℝ) = (r + 1) * r.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h3 : (r + 1 + n : ℕ) = r + (n + 1) := by omega
    rw [hc, h2, h3]
    have h4 : ((r : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

end Bond

end Kpz.Setting
