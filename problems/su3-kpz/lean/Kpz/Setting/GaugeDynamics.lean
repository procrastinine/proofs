import Kpz.Setting.Swap
import Kpz.Setting.Gauge

/-!
# The dynamics commutes with the global `U(d)` rotation

For a unitary `g ∈ U(d)`, `Γ_g = Gam hG` (conjugation by `g^{⊗ℤ}`, `Kpz/Setting/Gauge.lean`)
commutes with the Liouvillian on local vectors (`Gam_Kfun`: the permutation Hamiltonian commutes
with `g^{⊗Λ}`), hence with the dynamics (`Gam_U`).  Consequently the correlation series, the
measures `I_k`, `S_k` and the correlations `c_t(x)` are the same for `q` and `g q g^*`
(`phi_Gam`, `Ik_conj`, `Sk_conj`, `ct_conj`).  With `Kpz.Setting.exists_unitary_real_diag` this is
the reduction "`q` real diagonal without loss of generality" (sec:setting, lem:reality).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Filter Topology Matrix MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound Kpz.Fibre Kpz.Rows

open Kpz.Lax

variable {d : ℕ} [NeZero d] {G : Matrix (Fin d) (Fin d) ℂ} (hG : G * Gᴴ = 1)

include hG in
lemma conj_tp_loc2 {L : ℕ} (i j : Fin L) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (tp G : Matrix (Cfg d L) (Cfg d L) ℂ) * (loc i A * loc j B) * tp Gᴴ
      = loc i (G * A * Gᴴ) * loc j (G * B * Gᴴ) := by
  have hG' : Gᴴ * G = 1 := mul_eq_one_comm.mp hG
  rw [← conj_tp_loc hG, ← conj_tp_loc hG]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (tp Gᴴ) (tp G), tp_mul, hG', tp_one, Matrix.one_mul]

include hG in
lemma conj_tp_padL_tp2 {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    (tp G : Matrix (Cfg d L) (Cfg d L) ℂ) * padL d b L o 2 (tp2 A B) * tp Gᴴ
      = padL d b L o 2 (tp G * tp2 A B * tp Gᴴ) := by
  have e : (tp G : Matrix (Cfg d 2) (Cfg d 2) ℂ) * tp2 A B * tp Gᴴ = tp2 (G * A * Gᴴ) (G * B * Gᴴ) := by
    unfold tp2; exact conj_tp_loc2 hG 0 1 A B
  rw [padL_tp2 hL, conj_tp_loc2 hG, e, padL_tp2 hL]

include hG in
/-- Conjugation by `g^{⊗L}` commutes with placing a two-site operator in a frame. -/
lemma conj_tp_padL {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) :
    (tp G : Matrix (Cfg d L) (Cfg d L) ℂ) * padL d b L o 2 M * tp Gᴴ
      = padL d b L o 2 (tp G * M * tp Gᴴ) := by
  conv_lhs => rw [complete_two M]
  conv_rhs => rw [complete_two M]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    conj_tp_padL_tp2 hG hL]

namespace Bond

variable {η : Bond d}

include hG in
/-- If `g ⊗ g` commutes with the bond, `g^{⊗L}` commutes with every frame Hamiltonian. -/
lemma conj_tp_HZ (hB : (tp G : Matrix (Cfg d 2) (Cfg d 2) ℂ) * η.h * tp Gᴴ = η.h) (b : ℤ) (L : ℕ) :
    (tp G : Matrix (Cfg d L) (Cfg d L) ℂ) * η.HZ b L * tp Gᴴ = η.HZ b L := by
  unfold HZ
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun X _ => ?_
  unfold bondF
  split_ifs with h
  · rw [conj_tp_padL hG (by omega), hB]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- `Γ_g K_Λ = K_Λ Γ_g` for a bond commuting with `g ⊗ g`. -/
lemma Gam_KΛ (hB : (tp G : Matrix (Cfg d 2) (Cfg d 2) ℂ) * η.h * tp Gᴴ = η.h) (b : ℤ) (L : ℕ)
    (v : Hs d) : Gam hG (η.KΛ b L v) = η.KΛ b L (Gam hG v) := by
  have hG' : Gᴴ * G = 1 := mul_eq_one_comm.mp hG
  have hBA : (tp Gᴴ : Matrix (Cfg d L) (Cfg d L) ℂ) * tp G = 1 := by rw [tp_mul, hG', tp_one]
  have hH := conj_tp_HZ hG hB b L
  have h1 : (tp G : Matrix (Cfg d L) (Cfg d L) ℂ) * η.HZ b L = η.HZ b L * tp G := by
    calc (tp G : Matrix (Cfg d L) (Cfg d L) ℂ) * η.HZ b L
        = tp G * η.HZ b L * (tp Gᴴ * tp G) := by rw [hBA, Matrix.mul_one]
      _ = (tp G * η.HZ b L * tp Gᴴ) * tp G := by simp only [Matrix.mul_assoc]
      _ = η.HZ b L * tp G := by rw [hH]
  have h2 : η.HZ b L * (tp Gᴴ : Matrix (Cfg d L) (Cfg d L) ℂ) = tp Gᴴ * η.HZ b L := by
    calc η.HZ b L * (tp Gᴴ : Matrix (Cfg d L) (Cfg d L) ℂ)
        = (tp Gᴴ * tp G) * (η.HZ b L * tp Gᴴ) := by rw [hBA, Matrix.one_mul]
      _ = tp Gᴴ * (tp G * η.HZ b L * tp Gᴴ) := by simp only [Matrix.mul_assoc]
      _ = tp Gᴴ * η.HZ b L := by rw [hH]
  rw [η.KΛ_eq_emb, η.KΛ_eq_emb, Gam_emb, toMat_Gam]
  apply congrArg (emb b L)
  rw [Matrix.mul_sub, Matrix.sub_mul]
  apply congrArg₂ (· - ·)
  · rw [← Matrix.mul_assoc (tp G), h1]; simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]; rw [h2]

/-- `Γ_g K = K Γ_g` on local vectors, for a bond commuting with `g ⊗ g`. -/
lemma Gam_Kfun (hB : (tp G : Matrix (Cfg d 2) (Cfg d 2) ℂ) * η.h * tp Gᴴ = η.h) {v : Hs d}
    (hv : v ∈ Loc d) : Gam hG (η.Kfun v) = η.Kfun (Gam hG v) := by
  obtain ⟨N, hN⟩ := hv
  rw [η.Kfun_eq hN (b := -(N : ℤ) - 1) (L := 2 * N + 1 + 2) (by omega) (by push_cast; omega),
    η.Kfun_eq (Gam_mem_HL hG hN) (b := -(N : ℤ) - 1) (L := 2 * N + 1 + 2) (by omega)
      (by push_cast; omega), Gam_KΛ hG hB]

/-- **`Γ_g U_t = U_t Γ_g`** for a bond commuting with `g ⊗ g`: the dynamics commutes with the
global rotation (proof of lem:charge-indep). -/
theorem Gam_U (hB : (tp G : Matrix (Cfg d 2) (Cfg d 2) ℂ) * η.h * tp Gᴴ = η.h) (t : ℝ) (v : Hs d) :
    Gam hG (η.U t v) = η.U t (Gam hG v) :=
  η.U_comm_of (Gam hG) (fun F O hF hO => by
    rw [Gam_Kfun hG hB hO]
    exact η.Kloc_symm ⟨F, hF⟩ ⟨Gam hG O, ⟨_, Gam_mem_HL hG hO.choose_spec⟩⟩) t v

include hG in
/-- `c_t(x)` is the same for `q` and `g q g^*` when the bond commutes with `g ⊗ g`. -/
theorem ct_conj (hB : (tp G : Matrix (Cfg d 2) (Cfg d 2) ℂ) * η.h * tp Gᴴ = η.h)
    (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (x : ℤ) :
    η.ct (G * q * Gᴴ) t x = η.ct q t x := by
  unfold ct
  rw [← Gam_qv hG, ← Gam_qv hG, ← Gam_U hG hB, inner_Gam, chi_conj hG]

end Bond

include hG in
lemma conj_tp_HI (L : ℕ) :
    (tp G : Matrix (Cfg d L) (Cfg d L) ℂ) * Kpz.Rows.Finite.HI d L * tp Gᴴ = Kpz.Rows.Finite.HI d L := by
  unfold Kpz.Rows.Finite.HI
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · exact conj_tp_Psw hG _ _
  · rw [Matrix.mul_zero, Matrix.zero_mul]

include hG in
/-- The swap bond commutes with `g ⊗ g`. -/
lemma conj_tp_swap_h : (tp G : Matrix (Cfg d 2) (Cfg d 2) ℂ) * (swapBond d).h * tp Gᴴ = (swapBond d).h := by
  rw [swapBond_h]; exact conj_tp_Psw hG 0 1

/-- `Γ_g K_Λ = K_Λ Γ_g`. -/
lemma Gam_KΛ (b : ℤ) (L : ℕ) (v : Hs d) : Gam hG (KΛ b L v) = KΛ b L (Gam hG v) :=
  Bond.Gam_KΛ hG (conj_tp_swap_h hG) b L v

lemma Gam_mem_Loc {v : Hs d} (hv : v ∈ Loc d) : Gam hG v ∈ Loc d := by
  obtain ⟨N, hN⟩ := hv
  exact ⟨N, Gam_mem_HL hG hN⟩

/-- `Γ_g K = K Γ_g` on local vectors. -/
lemma Gam_Kfun {v : Hs d} (hv : v ∈ Loc d) : Gam hG ((swapBond d).Kfun v) = (swapBond d).Kfun (Gam hG v) :=
  Bond.Gam_Kfun hG (conj_tp_swap_h hG) hv

/-- **`Γ_g U_t = U_t Γ_g`**: the dynamics commutes with the global rotation. -/
theorem Gam_U (t : ℝ) (v : Hs d) : Gam hG (U t v) = U t (Gam hG v) :=
  Bond.Gam_U hG (conj_tp_swap_h hG) t v

/-- The correlation series is invariant under the global rotation. -/
theorem phi_Gam (A B : Hs d) (k t : ℝ) : (swapBond d).phi (Gam hG A) (Gam hG B) k t = (swapBond d).phi A B k t := by
  unfold Kpz.Setting.Bond.phi
  refine tsum_congr fun m => ?_
  rw [← Gam_Sh, ← Gam_U, inner_Gam]

theorem muB_Gam (B : Hs d) (k : ℝ) : (swapBond d).muB (Gam hG B) k = (swapBond d).muB B k := by
  apply congrArg bochnerMeasure
  funext t
  exact phi_Gam hG B B k t

include hG in
/-- `I_k` is the same for `q` and `g q g^*`. -/
theorem Ik_conj (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) : Ik (G * q * Gᴴ) k = Ik q k := by
  show (swapBond d).muB ((swapBond d).xv (G * q * Gᴴ)) k = (swapBond d).muB ((swapBond d).xv q) k
  rw [xv_swap, xv_swap, ← Gam_xv hG]; exact muB_Gam hG _ k

include hG in
/-- `S_k` is the same for `q` and `g q g^*`. -/
theorem Sk_conj (q : Matrix (Fin d) (Fin d) ℂ) (k : ℝ) : Sk (G * q * Gᴴ) k = Sk q k := by
  show (swapBond d).muB (ev (G * q * Gᴴ)) k = (swapBond d).muB (ev q) k
  rw [← Gam_ev hG]; exact muB_Gam hG _ k

include hG in
/-- `c_t(x)` is the same for `q` and `g q g^*`. -/
theorem ct_conj (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (x : ℤ) :
    ct (G * q * Gᴴ) t x = ct q t x :=
  Bond.ct_conj hG (conj_tp_swap_h hG) q t x

/-- The real diagonal form of a traceless Hermitian `q ≠ 0`: a unitary `g` such that
`g q g^*` is real, diagonal, traceless and nonzero. -/
theorem exists_real_diag {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) :
    ∃ G : Matrix (Fin d) (Fin d) ℂ, G * Gᴴ = 1 ∧ (G * q * Gᴴ).IsDiag ∧
      cj (G * q * Gᴴ) = G * q * Gᴴ ∧ G * q * Gᴴ ≠ 0 ∧ trace (G * q * Gᴴ) = 0 := by
  obtain ⟨G, hG, μ, hμ, hD⟩ := exists_unitary_real_diag hqH hq
  have hG' : Gᴴ * G = 1 := mul_eq_one_comm.mp hG
  refine ⟨G, hG, ?_, ?_, ?_, ?_⟩
  · rw [hD]; exact isDiag_diagonal _
  · rw [hD]
    ext i j
    rw [cj_apply, diagonal_apply]
    split_ifs
    · exact Complex.conj_ofReal _
    · exact star_zero _
  · intro h0
    apply hq0
    have : Gᴴ * (G * q * Gᴴ) * G = q := by
      simp only [Matrix.mul_assoc]
      rw [hG', Matrix.mul_one, ← Matrix.mul_assoc, hG', Matrix.one_mul]
    rw [← this, h0, Matrix.mul_zero, Matrix.zero_mul]
  · rw [hD, trace_diagonal]
    exact_mod_cast hμ

end Kpz.Setting
