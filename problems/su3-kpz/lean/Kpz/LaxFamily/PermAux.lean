import Kpz.LaxFamily.OneSite
import Kpz.Inputs.EndSym
import Kpz.Lax.Moments
import Kpz.Lax.TwoSite
import Kpz.CurrentBound.Concrete
import Kpz.Inputs.SymPowerAction

/-!
# The permutation chain: the auxiliary representations `Sym^s ℂ^d`

For the defining representation of `SU(d)` (`IsDefiningSU`), the auxiliary spaces
`Aux_s = Sym^s ℂ^d` of Part I (`Kpz.Lax.symRep`) carry representations `symAux` in the sense of
`Kpz.LaxFamily.Rep`, with `T^b = Q(D^b) = Σ_ij D^b_ij G_ij` (sec:lax).

* `IsDefiningSU.completeness`: `Σ_b D^b_ij D^b_kl = ½(δ_il δ_jk - δ_ij δ_kl/d)`.
* `symAux`: hermiticity, commutation relations, irreducibility (from ext:endsym, which makes the
  Casimir kernel of `End(Sym^s)` one-dimensional) and `τ(T^b T^c) = s(s+d)/(2d(d+1)) δ_bc`
  (from `Kpz.Lax.tau_gg`).
* `symX`: `X_s = Σ_b T^b ⊗ D^b = ½(X - s/d)` with Part I's `X = Σ G_yx ⊗ e_xy`, so
  `Z_s = 2X_s + s/d - (s-1)/2` is Part I's `Z` (the permutation-chain example after def:lax-family, with lem:lax-algebra).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.CurrentBound

/-! ### The orthonormal basis of `su(d)` -/

section Basis

variable {N d : ℕ} {S : Setting N d}

lemma IsDefiningSU.complete_herm (hS : IsDefiningSU S) (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : Mᴴ = M) (htr : trace M = 0) :
    M = ∑ b, (2 * trace (S.V.T b * M)) • S.V.T b := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hS.2.2 M hM htr)
  have hr' : M = ∑ b, (r b : ℂ) • S.V.T b := by
    rw [← hr]; simp_rw [Complex.coe_smul]
  have hcoef : ∀ c, 2 * trace (S.V.T c * M) = (r c : ℂ) := by
    intro c
    rw [hr', Finset.mul_sum, trace_sum]
    simp_rw [mul_smul_comm, trace_smul, hS.2.1 c, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  conv_lhs => rw [hr']
  simp_rw [hcoef]

lemma IsDefiningSU.complete (hS : IsDefiningSU S) (M : Matrix (Fin d) (Fin d) ℂ)
    (htr : trace M = 0) :
    M = ∑ b, (2 * trace (S.V.T b * M)) • S.V.T b := by
  set H1 : Matrix (Fin d) (Fin d) ℂ := (1 / 2 : ℂ) • (M + Mᴴ) with hH1
  set H2 : Matrix (Fin d) (Fin d) ℂ := (-Complex.I / 2) • (M - Mᴴ) with hH2
  have htrs : trace Mᴴ = 0 := by rw [trace_conjTranspose, htr, star_zero]
  have h1 : H1ᴴ = H1 := by
    rw [hH1, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1; simp
  have h2 : H2ᴴ = H2 := by
    rw [hH2, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [show (M - Mᴴ) = -(Mᴴ - M) by abel, smul_neg, ← neg_smul]
    congr 1; simp [Complex.conj_I]; ring
  have t1 : trace H1 = 0 := by rw [hH1, trace_smul, trace_add, htr, htrs]; simp
  have t2 : trace H2 = 0 := by rw [hH2, trace_smul, trace_sub, htr, htrs]; simp
  have hM : M = H1 + Complex.I • H2 := by
    rw [hH1, hH2, smul_smul]
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      have := Complex.I_mul_I; linear_combination (-1 / 2 : ℂ) * this
    rw [hI, ← smul_add]
    rw [show M + Mᴴ + (M - Mᴴ) = (2 : ℂ) • M by rw [two_smul]; abel, smul_smul]
    norm_num
  have e1 := hS.complete_herm H1 h1 t1
  have e2 := hS.complete_herm H2 h2 t2
  clear_value H1 H2
  subst hM
  conv_lhs => rw [e1, e2]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b _
  rw [smul_smul, ← add_smul]
  congr 1
  rw [mul_add, trace_add, mul_smul_comm, trace_smul, smul_eq_mul]
  ring

/-- The completeness relation `Σ_b D^b_ij D^b_kl = ½(δ_il δ_jk - δ_ij δ_kl/d)`. -/
lemma IsDefiningSU.completeness (hS : IsDefiningSU S) (i j k l : Fin d) :
    ∑ b, S.V.T b i j * S.V.T b k l
      = (1 / 2 : ℂ) * ((if i = l ∧ j = k then 1 else 0) - (if i = j ∧ k = l then 1 else 0) / d) := by
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  set M : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.single l k 1 - ((if l = k then (1 : ℂ) else 0) / d) • 1 with hMdef
  have htrs : trace (Matrix.single l k (1:ℂ)) = if l = k then 1 else 0 := by
    split_ifs with h
    · subst h; simp
    · simp [trace, h]
  have htr : trace M = 0 := by
    rw [hMdef, trace_sub, trace_smul, trace_one, htrs]
    simp only [Fintype.card_fin, smul_eq_mul]
    split_ifs <;> field_simp <;> simp
  have hcoef : ∀ b, trace (S.V.T b * M) = S.V.T b k l := by
    intro b
    rw [hMdef, mul_sub, trace_sub, mul_smul_comm, mul_one, trace_smul, hS.1 b, smul_zero,
      sub_zero]
    simp [trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  have h := congrFun (congrFun (hS.complete M htr) i) j
  simp only [hcoef, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [hMdef] at h
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.one_apply,
    smul_eq_mul] at h
  have h' : ∑ b, S.V.T b i j * S.V.T b k l = (1 / 2 : ℂ) * ∑ x, 2 * S.V.T x k l * S.V.T x i j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
  rw [h', ← h]
  congr 1
  have e1 : (if l = i ∧ k = j then (1:ℂ) else 0) = (if i = l ∧ j = k then 1 else 0) := by
    simp only [eq_comm]
  have e2 : (if l = k then (1:ℂ) else 0) / (d:ℂ) * (if i = j then 1 else 0)
      = (if i = j ∧ k = l then 1 else 0) / d := by
    by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2, eq_comm]
  rw [e1, e2]

lemma IsDefiningSU.cV (hS : IsDefiningSU S) (b : Fin N) : S.V.cT = 1 / (2 * d) := by
  have h := S.V.trace_orth b b
  rw [if_pos rfl, ntr, hS.2.1 b b, if_pos rfl, Fintype.card_fin] at h
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  have : ((S.V.cT : ℝ) : ℂ) = ((1 / (2 * d) : ℝ) : ℂ) := by rw [← h]; push_cast; field_simp
  exact_mod_cast this

end Basis

/-! ### The linear map `Q` -/

namespace QLin

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s : ℕ} (L : GlRel A d s)

/-- `Q(Y) = Σ_ab Y_ab G_ab` as a linear map. -/
def QL : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] A where
  toFun := L.Q
  map_add' X Y := by
    unfold GlRel.Q; simp [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    unfold GlRel.Q; simp [Matrix.smul_apply, mul_smul, Finset.smul_sum]

lemma QL_apply (Y : Matrix (Fin d) (Fin d) ℂ) : QL L Y = L.Q Y := rfl

lemma Q_add (Y Y' : Matrix (Fin d) (Fin d) ℂ) : L.Q (Y + Y') = L.Q Y + L.Q Y' :=
  (QL L).map_add Y Y'

lemma Q_sub (Y Y' : Matrix (Fin d) (Fin d) ℂ) : L.Q (Y - Y') = L.Q Y - L.Q Y' :=
  (QL L).map_sub Y Y'

lemma Q_smul (c : ℂ) (Y : Matrix (Fin d) (Fin d) ℂ) : L.Q (c • Y) = c • L.Q Y :=
  (QL L).map_smul c Y

lemma Q_sum {β : Type*} (t : Finset β) (Y : β → Matrix (Fin d) (Fin d) ℂ) :
    L.Q (∑ b ∈ t, Y b) = ∑ b ∈ t, L.Q (Y b) := map_sum (QL L) Y t

lemma Q_single (a b : Fin d) : L.Q (Matrix.single a b 1) = L.g a b := by
  unfold GlRel.Q
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [Matrix.single_apply, Ne.symm hc]
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero; intro e _; simp [Matrix.single_apply, Ne.symm hc]
  · simp

lemma Q_one : L.Q 1 = (s : ℂ) • (1 : A) := by
  rw [← L.tr]; unfold GlRel.Q
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc; simp [Matrix.one_apply, Ne.symm hc]
  · simp

lemma Q_zero : L.Q (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := (QL L).map_zero

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- `Q` is a Lie homomorphism. -/
lemma Q_comm (Y Y' : Matrix (Fin d) (Fin d) ℂ) :
    L.Q Y * L.Q Y' - L.Q Y' * L.Q Y = L.Q (Y * Y' - Y' * Y) := by
  have h : ∀ a b c e, ⁅L.g a b, L.g c e⁆
      = (if b = c then L.g a e else 0) - (if e = a then L.g c b else 0) := fun a b c e => by
    rw [Ring.lie_def]; exact L.comm a b c e
  have := (Kpz.Inputs.glAction L.g h).map_lie Y Y'
  simp only [Ring.lie_def] at this
  exact this.symm

lemma Q_conjTranspose {m : Type*} [Fintype m] [DecidableEq m] (L : GlRel (Matrix m m ℂ) d s)
    (hg : ∀ a b, (L.g a b)ᴴ = L.g b a) (Y : Matrix (Fin d) (Fin d) ℂ) : (L.Q Y)ᴴ = L.Q Yᴴ := by
  unfold GlRel.Q
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum, conjTranspose_smul, hg, conjTranspose_apply]
  rw [Finset.sum_comm]

end QLin

/-! ### The representations `Sym^s ℂ^d` -/

section SymAux

open QLin

variable {N d : ℕ} {S : Setting N d}

/-- The normalized trace as a linear map. -/
def ntrL (α : Type*) [Fintype α] [DecidableEq α] : Matrix α α ℂ →ₗ[ℂ] ℂ :=
  ((Fintype.card α : ℂ))⁻¹ • traceLinearMap α ℂ ℂ

lemma ntrL_apply {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    ntrL α M = ntr M := rfl

/-- `τ(Q(Y) Q(Y')) = K₂ Tr(Y Y')` for traceless `Y'` (lem:onesite(iv), via `Kpz.Lax.tau_gg`). -/
lemma ntr_QQ (hd : 2 ≤ d) (s : ℕ) (Y Y' : Matrix (Fin d) (Fin d) ℂ) (hY' : trace Y' = 0) :
    ntr ((symRep d s).Q Y * (symRep d s).Q Y') = K2 d s * trace (Y * Y') := by
  have : NeZero d := ⟨by omega⟩
  have hτ1 : ntrL (SymIdx d s) 1 = 1 := by rw [ntrL_apply, ntr_one]
  have hτc : ∀ x y, ntrL (SymIdx d s) (x * y) = ntrL (SymIdx d s) (y * x) := fun x y => by
    rw [ntrL_apply, ntrL_apply, ntr_mul_comm]
  have hexp : ntrL (SymIdx d s) ((symRep d s).Q Y * (symRep d s).Q Y')
      = ∑ a, ∑ b, ∑ c, ∑ e, Y a b * Y' c e
          * ntrL (SymIdx d s) ((symRep d s).g a b * (symRep d s).g c e) := by
    unfold GlRel.Q
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp_rw [smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  rw [← ntrL_apply, hexp]
  simp_rw [tau_gg (symRep d s) (ntrL (SymIdx d s)) hτ1 hτc hd, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero]
  have h1 : ∑ a, ∑ b, ∑ c, ∑ e, (if a = b ∧ c = e then Y a b * Y' c e * K1 d s else 0) = 0 := by
    have : ∀ a b, ∑ c, ∑ e, (if a = b ∧ c = e then Y a b * Y' c e * K1 d s else 0)
        = if a = b then Y a a * K1 d s * trace Y' else 0 := by
      intro a b
      split_ifs with hab
      · subst hab; simp only [true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [trace, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _; simp only [diag_apply]; ring
      · simp [hab]
    simp_rw [this, hY', mul_zero]
    simp
  rw [h1, zero_add]
  have h2 : ∀ a b, ∑ c, ∑ e, (if a = e ∧ b = c then Y a b * Y' c e * K2 d s else 0)
      = Y a b * Y' b a * K2 d s := by
    intro a b
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro e _ he; simp [Ne.symm he]
      · simp
    · intro c _ hc
      apply Finset.sum_eq_zero; intro e _
      simp [Ne.symm hc]
    · simp
  simp_rw [h2]
  rw [trace]
  simp only [diag_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

/-- The commutant of the `G_ab` on `Sym^s ℂ^d` is `ℂ·1` (from ext:endsym: the kernel of the
Casimir of `End(Sym^s)` is one-dimensional). -/
lemma symRep_commutant (hd : 2 ≤ d) (s : ℕ) (M : Matrix (SymIdx d s) (SymIdx d s) ℂ)
    (hM : ∀ a b, M * (symRep d s).g a b = (symRep d s).g a b * M) : ∃ z : ℂ, M = z • 1 := by
  have : NeZero d := ⟨by omega⟩
  have hE := Kpz.Inputs.endSym hd s
  have hcas : (symRep d s).cas M = 0 := by
    unfold GlRel.cas
    simp [hM]
  have hc0 : Kpz.Inputs.cj d 0 = 0 := by simp [Kpz.Inputs.cj, GlRel.cD]
  have hmem : M ∈ Kpz.Inputs.Hs d s 0 := by rw [Kpz.Inputs.mem_Hs, hcas, hc0, zero_smul]
  have h1 : (1 : Matrix (SymIdx d s) (SymIdx d s) ℂ) ∈ Kpz.Inputs.Hs d s 0 := by
    rw [Kpz.Inputs.mem_Hs, GlRel.cas_one, hc0, zero_smul]
  have hdim : Module.finrank ℂ (Kpz.Inputs.Hs d s 0) = 1 := by
    have h := hE.dim 0 (Nat.zero_le _)
    have h0 : (0 + d - 2).choose (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, show 0 + d - 1 = d - 1 by omega, Nat.choose_self] at h
    simpa using h
  have hne : (⟨1, h1⟩ : Kpz.Inputs.Hs d s 0) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero] at this
    exact one_ne_zero this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp hdim ⟨M, hmem⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

/-- If `M` commutes with every `Q(D^b)`, it commutes with every `Q(Y)`. -/
lemma comm_Q_of_comm (hS : IsDefiningSU S) (s : ℕ) (M : Matrix (SymIdx d s) (SymIdx d s) ℂ)
    (hM : ∀ b, M * (symRep d s).Q (S.V.T b) = (symRep d s).Q (S.V.T b) * M)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    M * (symRep d s).Q Y = (symRep d s).Q Y * M := by
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  set Y0 := Y - (trace Y / d) • (1 : Matrix (Fin d) (Fin d) ℂ) with hY0
  have hY : Y = Y0 + (trace Y / d) • 1 := by rw [hY0]; abel
  have htr : trace Y0 = 0 := by
    rw [hY0, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp; ring
  rw [hY, Q_add, Q_smul, Q_one, hS.complete Y0 htr, Q_sum]
  simp only [Q_smul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, hM, mul_one, one_mul]

variable (S) in
/-- `Aux_s = Sym^s ℂ^d` as a representation with `T^b = Q(D^b)`. -/
def symAux (hS : IsDefiningSU S) (s : ℕ) : Rep S.𝔤 (SymIdx d s) where
  T b := (symRep d s).Q (S.V.T b)
  herm b := by rw [Q_conjTranspose _ symRep_star, S.V.herm]
  comm b c := by
    rw [Q_comm, S.V.comm, Q_smul, Q_sum]
    simp_rw [Q_smul]
  irred M hM := by
    apply symRep_commutant S.two_le s M
    intro a b
    rw [← Q_single]
    exact comm_Q_of_comm hS s M hM _
  cT := (s : ℝ) * (s + d) / (2 * d * (d + 1))
  trace_orth b c := by
    rw [ntr_QQ S.two_le s _ _ (hS.1 c), hS.2.1 b c]
    have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
    split_ifs
    · unfold K2; push_cast; field_simp
    · simp

lemma symAux_T (hS : IsDefiningSU S) (s : ℕ) (b : Fin N) :
    (symAux S hS s).T b = (symRep d s).Q (S.V.T b) := rfl

/-! ### `X_s` and `Z_s` -/

/-- Part I's `G_ab ⊗ 1` on `Aux_s ⊗ V`. -/
abbrev symL (d s : ℕ) : GlRel (Matrix (SymIdx d s × Fin d) (SymIdx d s × Fin d) ℂ) d s :=
  (symRep d s).map (auxHom (SymIdx d s) (Fin d))

/-- Part I's matrix units `1 ⊗ e_xy` on `Aux_s ⊗ V`. -/
abbrev symU (d s : ℕ) : MU (Matrix (SymIdx d s × Fin d) (SymIdx d s × Fin d) ℂ) (Fin d) :=
  (stdMU (Fin d)).map (siteHom (SymIdx d s) (Fin d))

lemma symCommU (d s : ℕ) : CommU (symL d s) (symU d s) := by
  intro a b x y
  exact aux_site_comm _ _

lemma Xop_apply (s : ℕ) (a a' : SymIdx d s) (x x' : Fin d) :
    Xop (symL d s) (symU d s) (a, x) (a', x') = (symRep d s).g x' x a a' := by
  unfold Xop MU.blk
  simp only [GlRel.map_g, MU.map_E, auxHom_apply, siteHom_apply, stdMU_E, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.sum_apply, kronecker_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro y _ hy; simp [hy]
    · simp
  · intro y _ hy
    apply Finset.sum_eq_zero; intro z _; simp [hy]
  · simp

/-- `X_s = Σ_b T^b ⊗ D^b = ½(X - s/d)`. -/
lemma symX (hS : IsDefiningSU S) (s : ℕ) :
    Xof (symAux S hS s) = (1 / 2 : ℂ) • (Xop (symL d s) (symU d s) - ((s : ℂ) / d) • 1) := by
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  ext ⟨a, x⟩ ⟨a', x'⟩
  have htr := congrFun (congrFun (symRep d s).tr a) a'
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at htr
  set G : Fin d → Fin d → ℂ := fun i j => (symRep d s).g i j a a' with hG
  have hlhs : Xof (symAux S hS s) (a, x) (a', x')
      = ∑ i, ∑ j, G i j * ∑ b, S.V.T b i j * S.V.T b x x' := by
    simp only [Xof, symAux_T, Matrix.sum_apply, kronecker_apply, GlRel.Q, Matrix.smul_apply,
      smul_eq_mul, hG, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro b _
    ring
  rw [hlhs]
  simp_rw [hS.completeness]
  have hsum : ∑ i, ∑ j, G i j * ((1 / 2 : ℂ) * ((if i = x' ∧ j = x then 1 else 0)
      - (if i = j ∧ x = x' then 1 else 0) / d))
      = (1 / 2 : ℂ) * (G x' x - (if x = x' then ∑ i, G i i else 0) / d) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single x]
        · simp; ring
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi; apply Finset.sum_eq_zero; intro j _; simp [hi]
      · simp
    · by_cases hxx : x = x'
      · simp only [hxx, and_true, ite_true]
        rw [Finset.sum_div, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      · simp [hxx]
  rw [hsum]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Xop_apply, Matrix.one_apply, Prod.mk.injEq,
    smul_eq_mul, hG]
  rw [htr]
  by_cases hxx : x = x' <;> by_cases haa : a = a' <;> simp [hxx, haa]

/-- `Z_s = 2X_s + s/d - (s-1)/2` is Part I's `Z`. -/
lemma symZ (hS : IsDefiningSU S) (s : ℕ) :
    Zof (symAux S hS s) 2 ((s : ℝ) / d - ((s : ℝ) - 1) / 2) = Zop (symL d s) (symU d s) := by
  have hd : (d : ℂ) ≠ 0 := by have := S.two_le; exact_mod_cast (show d ≠ 0 by omega)
  rw [Zof_eq, symX, Zop, smul_smul, smul_sub, smul_smul]
  push_cast
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
  module

end SymAux

end Kpz.LaxFamily
