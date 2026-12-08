import Kpz.Inputs.EndSym
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# ext:endsym and the sector projections (eq:pjl)

`EA d t = End(Aux_t)` with the Hilbert–Schmidt pairing `ip X Y = Tr(X^* Y)`. ext:endsym is
the theorem `Kpz.Inputs.endSym` (`Kpz/Inputs/EndSym.lean`), stated as the structure `EndSym d t`
for the Casimir eigenspaces
`ℋ_j = ker(𝒞 - c_j)`, `c_j = j(j+d-1)`, of the conjugation action:

* `span` — `End(Aux_t) = ℋ_0 + ⋯ + ℋ_t`;
* `irred` — each `ℋ_j` (`j ≤ t`) is irreducible under the maps `J_ab = [G_ab, ·]`;
* `dim` — `dim ℋ_j = C(j+d-1, d-1)^2 - C(j+d-2, d-1)^2`.

Orthogonality and pairwise inequivalence are not assumed: they follow from the self-adjointness of
`𝒞` and the distinct eigenvalues (`ip_Hs_ortho`, `law_sum`).

* `Pj` — the projection onto `ℋ_j` (Lagrange interpolation polynomial in `𝒞`), with `sum_Pj`,
  `ip_Pj` (self-adjoint), `Pj_comm` (commutes with every map commuting with `𝒞`), `hsM_Pj`
  (its Hilbert–Schmidt norm is `dim ℋ_j`).
* `law_sum` — **Schur's lemma** in the form used by lem:sector-chain(i): for a family `F_ab`
  transforming like `e_ab` (`IsLaw`), `Σ_ab ‖F_ab Y‖^2 = Σ_k λ_k ‖Π_k Y‖^2` with
  `λ_k = Σ_ab ‖F_ab Π_k‖_HS^2 / dim ℋ_k`.
-/

noncomputable section

open Finset Matrix Kpz.Lax Polynomial

namespace Kpz.Rows.Finite

open Kpz.CurrentBound Kpz.Inputs

variable {d t : ℕ}

/-! ### The decomposition and the projections -/

lemma decomp (hd : 2 ≤ d) (Y : EA d t) :
    ∃ μ : ℕ → EA d t, (∀ i, μ i ∈ Hs d t i) ∧ ∑ i ∈ range (t + 1), μ i = Y := by
  have hY : Y ∈ ⨆ j ∈ range (t + 1), Hs d t j := by rw [(Kpz.Inputs.endSym hd t).span]; trivial
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ Y).mp hY
  exact ⟨fun i => μ i, fun i => (μ i).2, hμ⟩

lemma aeval_Hs {j : ℕ} {Y : EA d t} (hY : Y ∈ Hs d t j) (p : ℂ[X]) :
    aeval (casA d t) p Y = p.eval (cj d j) • Y := by
  by_cases h0 : Y = 0
  · subst h0; simp
  · exact Module.End.aeval_apply_of_hasEigenvector ⟨hY, h0⟩

/-- The Lagrange polynomial of the node `c_j`. -/
def lag (d t j : ℕ) : ℂ[X] := Lagrange.basis (range (t + 1)) (cj d) j

/-- The projection `Π_j` onto `ℋ_j` (zero for `j > t`). -/
def Pj (d t j : ℕ) : Module.End ℂ (EA d t) := if j ≤ t then aeval (casA d t) (lag d t j) else 0

lemma Pj_Hs (hd : 1 ≤ d) {i j : ℕ} (hi : i ≤ t) {Y : EA d t} (hY : Y ∈ Hs d t i) :
    Pj d t j Y = if i = j then Y else 0 := by
  unfold Pj
  by_cases hj : j ≤ t
  · rw [if_pos hj, aeval_Hs hY, lag]
    by_cases hij : i = j
    · subst hij
      rw [Lagrange.eval_basis_self (cj_injOn hd _) (mem_range.mpr (by omega)), one_smul, if_pos rfl]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (mem_range.mpr (by omega)), zero_smul,
        if_neg hij]
  · rw [if_neg hj, if_neg (by omega)]; rfl

lemma Pj_sum (hd : 1 ≤ d) (μ : ℕ → EA d t) (hμ : ∀ i, μ i ∈ Hs d t i) (j : ℕ) :
    Pj d t j (∑ i ∈ range (t + 1), μ i) = if j ≤ t then μ j else 0 := by
  rw [map_sum]
  rw [sum_congr rfl fun i hi => Pj_Hs hd (Nat.lt_succ_iff.mp (mem_range.mp hi)) (hμ i)]
  rw [sum_ite_eq']
  simp [Nat.lt_succ_iff]

lemma Pj_mem (hd : 2 ≤ d) (j : ℕ) (Y : EA d t) : Pj d t j Y ∈ Hs d t j := by
  obtain ⟨μ, hμ, rfl⟩ := decomp (by omega) Y
  rw [Pj_sum (by omega) μ hμ]
  split_ifs
  · exact hμ j
  · exact Submodule.zero_mem _

lemma sum_Pj (hd : 2 ≤ d) (Y : EA d t) :
    ∑ j ∈ range (t + 1), Pj d t j Y = Y := by
  obtain ⟨μ, hμ, rfl⟩ := decomp (by omega) Y
  refine sum_congr rfl fun j hj => ?_
  rw [Pj_sum (by omega) μ hμ, if_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))]

lemma Pj_Pj (hd : 2 ≤ d) (j k : ℕ) (Y : EA d t) :
    Pj d t k (Pj d t j Y) = if j ≤ t ∧ j = k then Pj d t j Y else 0 := by
  by_cases hj : j ≤ t
  · rw [Pj_Hs (by omega) hj (Pj_mem (by omega) j Y)]; simp [hj]
  · simp [Pj, hj]

lemma Pj_of_gt {j : ℕ} (hj : t < j) : Pj d t j = 0 := by simp [Pj, show ¬ j ≤ t by omega]

/-- `Π_j` commutes with every map commuting with `𝒞`. -/
lemma Pj_comm (hd : 2 ≤ d) (φ : Module.End ℂ (EA d t))
    (hφ : ∀ Y, (symRep d t).cas (φ Y) = φ ((symRep d t).cas Y)) (j : ℕ) (Y : EA d t) :
    Pj d t j (φ Y) = φ (Pj d t j Y) := by
  obtain ⟨μ, hμ, rfl⟩ := decomp (by omega) Y
  have hφμ : ∀ i, φ (μ i) ∈ Hs d t i := fun i => by
    rw [mem_Hs, hφ, (mem_Hs.mp (hμ i)), map_smul]
  rw [map_sum, Pj_sum (by omega) _ hφμ, Pj_sum (by omega) μ hμ]
  split_ifs <;> simp

/-! ### The Hilbert–Schmidt pairing -/

/-- `⟨X, Y⟩ = Tr(X^* Y)`. -/
def ip (X Y : EA d t) : ℂ := trace (Xᴴ * Y)

lemma ip_eq_inner (X Y : EA d t) : ip X Y = inner ℂ (hsEquiv X) (hsEquiv Y) := by
  rw [inner_hsEquiv]; rfl

lemma ip_add_left (X X' Y : EA d t) : ip (X + X') Y = ip X Y + ip X' Y := by
  simp [ip, conjTranspose_add, Matrix.add_mul, trace_add]

lemma ip_add_right (X Y Y' : EA d t) : ip X (Y + Y') = ip X Y + ip X Y' := by
  simp [ip, Matrix.mul_add, trace_add]

lemma ip_sub_left (X X' Y : EA d t) : ip (X - X') Y = ip X Y - ip X' Y := by
  simp [ip, conjTranspose_sub, Matrix.sub_mul, trace_sub]

lemma ip_sub_right (X Y Y' : EA d t) : ip X (Y - Y') = ip X Y - ip X Y' := by
  simp [ip, Matrix.mul_sub, trace_sub]

lemma ip_smul_left (c : ℂ) (X Y : EA d t) : ip (c • X) Y = star c * ip X Y := by
  simp [ip, conjTranspose_smul, trace_smul]

lemma ip_smul_right (c : ℂ) (X Y : EA d t) : ip X (c • Y) = c * ip X Y := by
  simp [ip, trace_smul]

lemma ip_zero_left (Y : EA d t) : ip 0 Y = 0 := by simp [ip]

lemma ip_zero_right (X : EA d t) : ip X 0 = 0 := by simp [ip]

lemma ip_sum_left {ι : Type*} (s : Finset ι) (X : ι → EA d t) (Y : EA d t) :
    ip (∑ i ∈ s, X i) Y = ∑ i ∈ s, ip (X i) Y := by
  simp [ip, conjTranspose_sum, Matrix.sum_mul, trace_sum]

lemma ip_sum_right {ι : Type*} (s : Finset ι) (X : EA d t) (Y : ι → EA d t) :
    ip X (∑ i ∈ s, Y i) = ∑ i ∈ s, ip X (Y i) := by
  simp [ip, Matrix.mul_sum, trace_sum]

lemma ip_self (X : EA d t) : ip X X = ((hn X ^ 2 : ℝ) : ℂ) := by
  rw [hn_sq, ip]
  apply Complex.ext
  · simp
  · simp [trace_self_im]

lemma ip_conj (X Y : EA d t) : star (ip X Y) = ip Y X := by
  rw [ip_eq_inner, ip_eq_inner]; exact inner_conj_symm _ _

lemma ip_ext {Z Z' : EA d t} (h : ∀ X, ip X Z = ip X Z') : Z = Z' := by
  apply hsEquiv.injective
  apply ext_inner_left ℂ
  intro v
  have := h (hsEquiv.symm v)
  rwa [ip_eq_inner, ip_eq_inner, LinearEquiv.apply_symm_apply] at this

lemma ip_adg (a b : Fin d) (X Y : EA d t) :
    ip (adg (symRep d t) a b X) Y = ip X (adg (symRep d t) b a Y) := by
  unfold ip adg
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, symRep_star, Matrix.sub_mul,
    Matrix.mul_sub, trace_sub, trace_sub]
  congr 1
  · rw [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

lemma ip_acg (a b : Fin d) (X Y : EA d t) :
    ip (acg (symRep d t) a b X) Y = ip X (acg (symRep d t) b a Y) := by
  unfold ip acg
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, symRep_star, Matrix.add_mul,
    Matrix.mul_add, trace_add, trace_add]
  congr 1
  · rw [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

lemma cas_eq_sum (M : EA d t) :
    (symRep d t).cas M = (2 : ℂ)⁻¹ • ∑ e, ∑ f, adg (symRep d t) e f (adg (symRep d t) f e M) :=
  rfl

lemma ip_cas (X Y : EA d t) : ip ((symRep d t).cas X) Y = ip X ((symRep d t).cas Y) := by
  rw [cas_eq_sum, cas_eq_sum, ip_smul_left, ip_smul_right, ip_sum_left, ip_sum_right]
  congr 1
  · simp
  · refine sum_congr rfl fun e _ => ?_
    rw [ip_sum_left, ip_sum_right]
    refine sum_congr rfl fun f _ => ?_
    rw [ip_adg, ip_adg]

lemma ip_Hs_ortho (hd : 1 ≤ d) {i j : ℕ} (hij : i ≠ j) {X Y : EA d t} (hX : X ∈ Hs d t i)
    (hY : Y ∈ Hs d t j) : ip X Y = 0 := by
  have h := ip_cas X Y
  rw [mem_Hs.mp hX, mem_Hs.mp hY, ip_smul_left, ip_smul_right, star_cj] at h
  have : (cj d i - cj d j) * ip X Y = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) (cj_ne hd hij)
  · exact h1

lemma ip_Pj (hd : 2 ≤ d) (j : ℕ) (X Y : EA d t) :
    ip (Pj d t j X) Y = ip X (Pj d t j Y) := by
  obtain ⟨μ, hμ, rfl⟩ := decomp (by omega) X
  obtain ⟨ν, hν, rfl⟩ := decomp (by omega) Y
  rw [Pj_sum (by omega) μ hμ, Pj_sum (by omega) ν hν]
  split_ifs with hj
  · rw [ip_sum_left, ip_sum_right]
    rw [sum_eq_single j, sum_eq_single j]
    · intro i _ hi; exact ip_Hs_ortho (by omega) hi (hμ i) (hν j)
    · intro h; exact absurd (mem_range.mpr (by omega)) h
    · intro i _ hi; exact ip_Hs_ortho (by omega) (Ne.symm hi) (hμ j) (hν i)
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [ip_zero_left, ip_zero_right]

lemma ip_Pj_self (hd : 2 ≤ d) (j : ℕ) (Y : EA d t) :
    ip Y (Pj d t j Y) = ((hn (Pj d t j Y) ^ 2 : ℝ) : ℂ) := by
  rw [← ip_self, ip_Pj (by omega), Pj_Pj (by omega)]
  by_cases hj : j ≤ t
  · simp [hj]
  · simp [Pj_of_gt (show t < j by omega)]

lemma hn_sq_Pj (hd : 2 ≤ d) (Y : EA d t) :
    hn Y ^ 2 = ∑ j ∈ range (t + 1), hn (Pj d t j Y) ^ 2 := by
  conv_lhs => rw [← sum_Pj (by omega) Y]
  refine hn_sum_sq_orth _ _ fun i hi j hj hij => ?_
  exact ip_Hs_ortho (by omega) hij (Pj_mem (by omega) i Y) (Pj_mem (by omega) j Y)

/-! ### Adjoints -/

/-- The Hilbert–Schmidt adjoint of a map of `End(Aux_t)`. -/
def adjA (φ : Module.End ℂ (EA d t)) : Module.End ℂ (EA d t) :=
  (hsEquiv (m := SymIdx d t)).symm.toLinearMap ∘ₗ
    LinearMap.adjoint ((hsEquiv (m := SymIdx d t)).toLinearMap ∘ₗ φ ∘ₗ
      (hsEquiv (m := SymIdx d t)).symm.toLinearMap) ∘ₗ (hsEquiv (m := SymIdx d t)).toLinearMap

lemma ip_adjA (φ : Module.End ℂ (EA d t)) (X Y : EA d t) : ip X (adjA φ Y) = ip (φ X) Y := by
  rw [ip_eq_inner, ip_eq_inner]
  simp only [adjA, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rw [LinearMap.adjoint_inner_right]
  simp

/-! ### Schur's lemma for invariant forms -/

/-- `F_ab` transforms like the site letter `e_ab`. -/
def IsLaw (F : Fin d → Fin d → Module.End ℂ (EA d t)) : Prop :=
  ∀ a b c e (Y : EA d t), F a b (adg (symRep d t) c e Y) = adg (symRep d t) c e (F a b Y)
    + (if a = c then F e b Y else 0) - (if b = e then F a c Y else 0)

/-- `β(X, Y) = Σ_ab ⟨F_ab X, F_ab Y⟩`. -/
def betaF (F : Fin d → Fin d → Module.End ℂ (EA d t)) (X Y : EA d t) : ℂ :=
  ∑ a, ∑ b, ip (F a b X) (F a b Y)

lemma betaF_inv {F : Fin d → Fin d → Module.End ℂ (EA d t)} (hF : IsLaw F) (c e : Fin d)
    (X Y : EA d t) :
    betaF F X (adg (symRep d t) c e Y) = betaF F (adg (symRep d t) e c X) Y := by
  unfold betaF
  have h1 : ∀ a b, ip (F a b X) (F a b (adg (symRep d t) c e Y))
      = ip (adg (symRep d t) e c (F a b X)) (F a b Y)
        + (if a = c then ip (F a b X) (F e b Y) else 0)
        - (if b = e then ip (F a b X) (F a c Y) else 0) := by
    intro a b
    rw [hF, ip_sub_right, ip_add_right, ip_adg]
    congr 2 <;> split_ifs <;> simp [ip_zero_right]
  have h2 : ∀ a b, ip (F a b (adg (symRep d t) e c X)) (F a b Y)
      = ip (adg (symRep d t) e c (F a b X)) (F a b Y)
        + (if a = e then ip (F c b X) (F a b Y) else 0)
        - (if b = c then ip (F a e X) (F a b Y) else 0) := by
    intro a b
    rw [hF, ip_sub_left, ip_add_left]
    congr 2 <;> split_ifs <;> simp [ip_zero_left]
  have s1 : ∀ (f : Fin d → Fin d → ℂ) (c : Fin d),
      ∑ a, ∑ b, (if a = c then f a b else 0) = ∑ b, f c b := by
    intro f c
    rw [sum_congr rfl fun a _ => (show ∑ b, (if a = c then f a b else 0)
      = if a = c then ∑ b, f a b else 0 by split_ifs <;> simp)]
    rw [sum_ite_eq']; simp
  have s2 : ∀ (f : Fin d → Fin d → ℂ) (c : Fin d),
      ∑ a, ∑ b, (if b = c then f a b else 0) = ∑ a, f a c := by
    intro f c; simp
  simp_rw [h1, h2, sum_sub_distrib, sum_add_distrib]
  rw [s1 (fun a b => ip (F a b X) (F e b Y)), s1 (fun a b => ip (F c b X) (F a b Y)),
    s2 (fun a b => ip (F a b X) (F a c Y)), s2 (fun a b => ip (F a e X) (F a b Y))]

/-- `B = Σ_ab F_ab^* F_ab`. -/
def Bop (F : Fin d → Fin d → Module.End ℂ (EA d t)) : Module.End ℂ (EA d t) :=
  ∑ a, ∑ b, adjA (F a b) ∘ₗ F a b

lemma ip_Bop (F : Fin d → Fin d → Module.End ℂ (EA d t)) (X Y : EA d t) :
    ip X (Bop F Y) = betaF F X Y := by
  unfold Bop betaF
  simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply]
  rw [ip_sum_right]
  refine sum_congr rfl fun a _ => ?_
  rw [ip_sum_right]
  refine sum_congr rfl fun b _ => ?_
  rw [ip_adjA]

lemma Bop_adg {F : Fin d → Fin d → Module.End ℂ (EA d t)} (hF : IsLaw F) (c e : Fin d)
    (Y : EA d t) : Bop F (adg (symRep d t) c e Y) = adg (symRep d t) c e (Bop F Y) := by
  apply ip_ext; intro X
  rw [ip_Bop, betaF_inv hF, ← ip_Bop, ip_adg]

lemma adg_smul' (a b : Fin d) (c : ℂ) (Y : EA d t) :
    adg (symRep d t) a b (c • Y) = c • adg (symRep d t) a b Y := by
  unfold adg; rw [mul_smul_comm, smul_mul_assoc, smul_sub]

lemma adg_add' (a b : Fin d) (Y Y' : EA d t) :
    adg (symRep d t) a b (Y + Y') = adg (symRep d t) a b Y + adg (symRep d t) a b Y' := by
  unfold adg; rw [mul_add, add_mul]; abel

lemma adg_sum' (a b : Fin d) {ι : Type*} (s : Finset ι) (Y : ι → EA d t) :
    adg (symRep d t) a b (∑ i ∈ s, Y i) = ∑ i ∈ s, adg (symRep d t) a b (Y i) := by
  unfold adg; rw [mul_sum, sum_mul, ← sum_sub_distrib]

lemma Bop_cas {F : Fin d → Fin d → Module.End ℂ (EA d t)} (hF : IsLaw F) (Y : EA d t) :
    Bop F ((symRep d t).cas Y) = (symRep d t).cas (Bop F Y) := by
  rw [cas_eq_sum, cas_eq_sum, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [Bop_adg hF, Bop_adg hF]

lemma adg_mem_Hs (a b : Fin d) {j : ℕ} {Y : EA d t} (hY : Y ∈ Hs d t j) :
    adg (symRep d t) a b Y ∈ Hs d t j := by
  rw [mem_Hs, cas_adg, mem_Hs.mp hY, adg_smul']

lemma choose_pascal (hd : 2 ≤ d) (j : ℕ) :
    (j + d - 1).choose (d - 1) = (j + d - 2).choose (d - 2) + (j + d - 2).choose (d - 1) := by
  have e1 : j + d - 1 = (j + d - 2) + 1 := by omega
  have e2 : d - 1 = (d - 2) + 1 := by omega
  rw [e1, e2, Nat.choose_succ_succ]

/-- The closed form `(d-1) h_j = (2j+d-1) C(j+d-2, d-2)^2`. -/
lemma dim_closed (hd : 2 ≤ d) (j : ℕ) :
    ((j + d - 1).choose (d - 1)) ^ 2 - ((j + d - 2).choose (d - 1)) ^ 2
      = (2 * j + d - 1) * ((j + d - 2).choose (d - 2)) ^ 2 / (d - 1) := by
  have hB : (j + d - 2).choose (d - 1) * (d - 1) = (j + d - 2).choose (d - 2) * j := by
    have h := Nat.choose_succ_right_eq (j + d - 2) (d - 2)
    rw [show d - 2 + 1 = d - 1 by omega, show j + d - 2 - (d - 2) = j by omega] at h
    exact h
  rw [choose_pascal hd]
  generalize (j + d - 2).choose (d - 2) = E at hB ⊢
  generalize (j + d - 2).choose (d - 1) = B at hB ⊢
  have hsq : (E + B) ^ 2 - B ^ 2 = E * (E + 2 * B) := by
    have : (E + B) ^ 2 = E * (E + 2 * B) + B ^ 2 := by ring
    omega
  rw [hsq]
  have hd1 : 0 < d - 1 := by omega
  symm
  apply Nat.div_eq_of_eq_mul_left hd1
  have : (2 * j + d - 1) = 2 * j + (d - 1) := by omega
  rw [this]
  nlinarith [hB]

lemma dim_pos (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ t) :
    0 < Module.finrank ℂ (Hs d t j) := by
  have h := (Kpz.Inputs.endSym hd t).dim j hj
  have h1 : (j + d - 2).choose (d - 1) < (j + d - 1).choose (d - 1) := by
    rw [choose_pascal hd]
    have : 0 < (j + d - 2).choose (d - 2) := Nat.choose_pos (by omega)
    omega
  have : ((j + d - 2).choose (d - 1)) ^ 2 < ((j + d - 1).choose (d - 1)) ^ 2 :=
    Nat.pow_lt_pow_left h1 two_ne_zero
  omega

/-- **Schur**: `B` is a scalar on each `ℋ_k`. -/
lemma Bop_scalar (hd : 2 ≤ d) {F : Fin d → Fin d → Module.End ℂ (EA d t)}
    (hF : IsLaw F) {k : ℕ} (hk : k ≤ t) : ∃ c : ℂ, ∀ Y ∈ Hs d t k, Bop F Y = c • Y := by
  set V := Hs d t k
  have hV : ∀ y ∈ V, Bop F y ∈ V := by
    intro y hy; rw [mem_Hs, ← Bop_cas hF, mem_Hs.mp hy, map_smul]
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (dim_pos hd hk)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((Bop F).restrict hV)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv1 : Bop F (v : EA d t) = c • (v : EA d t) := by
    have := Module.End.mem_eigenspace_iff.mp hv.1
    have := congrArg Subtype.val this
    simpa [LinearMap.restrict_apply] using this
  let W : Submodule ℂ (EA d t) := V ⊓ LinearMap.ker (Bop F - c • LinearMap.id)
  have hW : W ≤ V := inf_le_left
  have hWinv : ∀ a b : Fin d, ∀ Y ∈ W, adg (symRep d t) a b Y ∈ W := by
    intro a b Y hY
    obtain ⟨hY1, hY2⟩ := Submodule.mem_inf.mp hY
    refine Submodule.mem_inf.mpr ⟨adg_mem_Hs a b hY1, ?_⟩
    rw [LinearMap.mem_ker] at hY2 ⊢
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hY2 ⊢
    rw [Bop_adg hF, sub_eq_zero.mp hY2, adg_smul', sub_self]
  have hvW : (v : EA d t) ∈ W := by
    refine Submodule.mem_inf.mpr ⟨v.2, ?_⟩
    rw [LinearMap.mem_ker]
    simp [hv1]
  rcases (Kpz.Inputs.endSym hd t).irred k hk W hW hWinv with h | h
  · exfalso
    rw [h, Submodule.mem_bot] at hvW
    exact hv.2 (Subtype.ext hvW)
  · refine ⟨c, fun Y hY => ?_⟩
    have hY' : Y ∈ W := by rw [h]; exact hY
    have := (Submodule.mem_inf.mp hY').2
    rw [LinearMap.mem_ker] at this
    simpa [sub_eq_zero] using this

/-! ### Hilbert–Schmidt norms of maps -/

/-- `‖φ‖_HS^2 = Σ_{ij} ‖φ(e_ij)‖^2`. -/
def hsM (φ : Module.End ℂ (EA d t)) : ℝ :=
  ∑ p : SymIdx d t × SymIdx d t, hn (φ (Matrix.single p.1 p.2 1)) ^ 2

lemma ip_single (i j : SymIdx d t) (X : EA d t) : ip (Matrix.single i j 1) X = X i j := by
  unfold ip
  rw [conjTranspose_single, star_one, trace, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp only [diag_apply]
    exact single_mul_apply_of_ne (c := (1 : ℂ)) j i k k hk X
  · simp

lemma hn_sq_entries (X : EA d t) : hn X ^ 2 = ∑ p : SymIdx d t × SymIdx d t, ‖X p.1 p.2‖ ^ 2 := by
  rw [← hr_eq_hn, hr_sq_sum, Fintype.sum_prod_type]

lemma hsM_adj (φ ψ : Module.End ℂ (EA d t)) (h : ∀ X Y, ip (φ X) Y = ip X (ψ Y)) :
    hsM φ = hsM ψ := by
  have e : ∀ p q : SymIdx d t × SymIdx d t,
      ‖φ (Matrix.single p.1 p.2 1) q.1 q.2‖ = ‖ψ (Matrix.single q.1 q.2 1) p.1 p.2‖ := by
    intro p q
    have h1 := h (Matrix.single p.1 p.2 1) (Matrix.single q.1 q.2 1)
    rw [ip_single, ← ip_conj, ip_single] at h1
    rw [← h1, norm_star]
  unfold hsM
  simp_rw [hn_sq_entries]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  rw [e]

lemma stdBasis_repr (X : EA d t) (p : SymIdx d t × SymIdx d t) :
    (Matrix.stdBasis ℂ (SymIdx d t) (SymIdx d t)).repr X p = X p.1 p.2 := by
  simp [Matrix.stdBasis, Module.Basis.map_repr, Pi.basis_repr,
    Pi.basisFun_repr]

lemma trace_eq_sum (φ : Module.End ℂ (EA d t)) :
    LinearMap.trace ℂ (EA d t) φ = ∑ p : SymIdx d t × SymIdx d t,
      φ (Matrix.single p.1 p.2 1) p.1 p.2 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (SymIdx d t) (SymIdx d t)), Matrix.trace]
  refine sum_congr rfl fun p _ => ?_
  rw [diag_apply, LinearMap.toMatrix_apply, stdBasis_repr, ← Prod.mk.eta (p := p),
    Matrix.stdBasis_eq_single]

lemma hsM_Pj (hd : 2 ≤ d) {k : ℕ} (hk : k ≤ t) :
    hsM (Pj d t k) = Module.finrank ℂ (Hs d t k) := by
  have hproj : LinearMap.IsProj (Hs d t k) (Pj d t k) :=
    ⟨fun x => Pj_mem (by omega) k x, fun x hx => by
      rw [Pj_Hs (by omega) hk hx, if_pos rfl]⟩
  have htr := hproj.trace
  rw [trace_eq_sum] at htr
  have h : ∀ p : SymIdx d t × SymIdx d t, ((hn (Pj d t k (Matrix.single p.1 p.2 1)) ^ 2 : ℝ) : ℂ)
      = Pj d t k (Matrix.single p.1 p.2 1) p.1 p.2 := by
    intro p
    rw [← ip_Pj_self (by omega), ip_single]
  unfold hsM
  have : ((∑ p : SymIdx d t × SymIdx d t, hn (Pj d t k (Matrix.single p.1 p.2 1)) ^ 2 : ℝ) : ℂ)
      = ((Module.finrank ℂ (Hs d t k) : ℕ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun p _ => h p]; exact htr
  exact_mod_cast this

/-- `λ_k = Σ_ab ‖F_ab Π_k‖_HS^2 / dim ℋ_k`. -/
def lamF (F : Fin d → Fin d → Module.End ℂ (EA d t)) (k : ℕ) : ℝ :=
  (∑ a, ∑ b, hsM (F a b ∘ₗ Pj d t k)) / Module.finrank ℂ (Hs d t k)

/-- **lem:sector-chain(i), Schur form**: `Σ_ab ‖F_ab Y‖^2 = Σ_k λ_k ‖Π_k Y‖^2`. -/
theorem law_sum (hd : 2 ≤ d) {F : Fin d → Fin d → Module.End ℂ (EA d t)}
    (hF : IsLaw F) (Y : EA d t) :
    ∑ a, ∑ b, hn (F a b Y) ^ 2 = ∑ k ∈ range (t + 1), lamF F k * hn (Pj d t k Y) ^ 2 := by
  -- the scalars
  have hsc : ∀ k, ∃ c : ℂ, ∀ Y ∈ Hs d t k, k ≤ t → Bop F Y = c • Y := by
    intro k
    by_cases hk : k ≤ t
    · obtain ⟨c, hc⟩ := Bop_scalar hd hF hk; exact ⟨c, fun Y hY _ => hc Y hY⟩
    · exact ⟨0, fun _ _ h => absurd h hk⟩
  choose c hc using hsc
  have hB : ∀ Y, Bop F Y = ∑ k ∈ range (t + 1), c k • Pj d t k Y := by
    intro Y
    conv_lhs => rw [← sum_Pj hd Y]
    rw [map_sum]
    exact sum_congr rfl fun k hk =>
      hc k _ (Pj_mem hd k Y) (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have hmain : ∀ Y, ∑ a, ∑ b, hn (F a b Y) ^ 2
      = ∑ k ∈ range (t + 1), (c k).re * hn (Pj d t k Y) ^ 2 := by
    intro Y
    have h1 : ((∑ a, ∑ b, hn (F a b Y) ^ 2 : ℝ) : ℂ) = ip Y (Bop F Y) := by
      rw [ip_Bop, betaF, Complex.ofReal_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun b _ => (ip_self _).symm
    have h2 : ip Y (Bop F Y) = ∑ k ∈ range (t + 1), c k * ((hn (Pj d t k Y) ^ 2 : ℝ) : ℂ) := by
      rw [hB, ip_sum_right]
      refine sum_congr rfl fun k _ => ?_
      rw [ip_smul_right, ip_Pj_self hd]
    have h3 := congrArg Complex.re (h1.trans h2)
    rw [Complex.ofReal_re] at h3
    rw [h3, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.re_mul_ofReal]
  rw [hmain]
  refine sum_congr rfl fun k hk => ?_
  have hkt : k ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hk)
  congr 1
  -- identify `Re c_k` with `λ_k`
  unfold lamF
  have hpos : (0 : ℝ) < Module.finrank ℂ (Hs d t k) := by exact_mod_cast dim_pos hd hkt
  rw [eq_div_iff hpos.ne', ← hsM_Pj hd hkt]
  unfold hsM
  rw [mul_sum]
  simp only [LinearMap.comp_apply]
  have hswap : (∑ a : Fin d, ∑ b : Fin d, ∑ p : SymIdx d t × SymIdx d t,
        hn (F a b (Pj d t k (Matrix.single p.1 p.2 1))) ^ 2)
      = ∑ p : SymIdx d t × SymIdx d t, ∑ a : Fin d, ∑ b : Fin d,
        hn (F a b (Pj d t k (Matrix.single p.1 p.2 1))) ^ 2 := by
    exact (sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
  rw [hswap]
  refine sum_congr rfl fun p _ => ?_
  rw [hmain, sum_eq_single k]
  · rw [Pj_Pj hd, if_pos ⟨hkt, rfl⟩]
  · intro k' _ hk'; rw [Pj_Pj hd, if_neg (fun h => hk' h.2.symm)]; simp [hn]
  · intro h; exact absurd hk h

end Kpz.Rows.Finite
