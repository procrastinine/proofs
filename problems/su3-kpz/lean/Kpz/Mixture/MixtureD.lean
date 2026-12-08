import Kpz.Mixture.Constituent
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# The `SU(d)` mixture structure of the two-measurement transfer

thm:mixture, eq:mixture.  Let `W` be a unitary on `(ℂ^d)^{⊗L}` commuting with
`g^{⊗L}` for every `g ∈ SU(d)`, `A` a set of sites, `q = diag(q_1, …, q_d)`, `q_i = (d+1)/2 - i`,
and `J` the two-measurement transfer of `Q_A = Σ_{x ∈ A} q_x` (law `twoLaw W (prinZ A)`).  There are
finitely many labels `λ_1 ≥ … ≥ λ_d = 0` with `d ∣ |λ|`, and weights `w_λ ≥ 0` with
`Σ_λ w_λ = 1`, such that for all real `θ`

`E e^{iθJ} Π_{i<j} sinc((j-i)θ/2) = Σ_λ w_λ Π_{i<j} sinc((λ_i - λ_j + j - i)θ/2)`

(`mixture_identity`).  Part (i), the case `d = 3` with `a = λ_1 - λ_2`, `b = λ_2`, is
`mixture_identity_three`.  The identities in law of thm:mixture are derived from these in
`Kpz.Mixture.mixture_law` and `Kpz.Mixture.mixture_law_three`.

The proof follows that of thm:mixture.

* `Ψ(u) = ⟨W, π(u) W⟩`, `π(u) X = u_A X u_A^*`, is a class function on `U(d)`
  (`Kpz.Mixture.class_unitaryConj`), so `Ψ = Σ_i c_i χ_{U_i}` with `c_i ≥ 0` over the irreducible
  invariant subspaces `U_i` of an orthogonal decomposition (`Kpz.Rep.class_expansion`; no Haar
  measure is used).
* The character of `U_i` on diagonal matrices with determinant `1` is the Weyl character
  `det(z_i^{λ_j + d - j}) / det(z_i^{d-j})` of a label with `d ∣ |λ|`
  (`Kpz.Mixture.exists_label`).
* At `z = e^{-iθq}`, `Ψ = Tr(1) E e^{iθJ}` (`Kpz.Mixture.conjRep_prinPoint`) and the two alternants
  are products of sines (`Kpz.Mixture.alternant_prinPoint`); dividing gives eq:mixture for
  `θ ≠ 0`, and continuity gives it at `θ = 0`.  The value at `θ = 0` is `Σ_λ w_λ = 1`.

The weight of a label is `w_λ = Σ_{i : λ(U_i) = λ} c_i d_λ / Tr(1)`, with
`c_i = ‖P_{U_i} W‖² / dim U_i`.  Since `dim U_i = d_λ` (Weyl's dimension formula, which the
proof does not need), this is the weight `‖P_λ W‖² / Tr(1)` of the proof of thm:mixture, `P_λ` the
projection onto the `λ`-isotypic subspace.
-/

noncomputable section
open Matrix Finset MeasureTheory
open scoped Kronecker InnerProductSpace
namespace Kpz.Mixture
open Kpz.Lax Kpz.Experiment Kpz.Rep WithLp

variable {d L : ℕ}

/-- Grouping a sum over constituents by their labels. -/
lemma sum_image_filter_mul {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (g : ι → κ) (a : ι → ℝ)
    (f : κ → ℂ) :
    ∑ k ∈ s.image g, ((∑ i ∈ s with g i = k, a i : ℝ) : ℂ) * f k =
      ∑ i ∈ s, (a i : ℂ) * f (g i) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := s.image g)
    (fun i hi => Finset.mem_image_of_mem g hi)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- The principal torus element `e^{-iθq} = diag(e^{-iθ q_1}, …, e^{-iθ q_d})` of `U(d)`. -/
def prinUnitary (θ : ℝ) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨diagonal (prinPoint d 1 θ), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [Pi.star_apply, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      prinPoint_norm norm_one θ i]
    simp⟩

lemma coe_prinUnitary (θ : ℝ) :
    ((prinUnitary θ : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
      diagonal (prinPoint d 1 θ) := rfl

variable [NeZero d]

/-- `Ψ(e^{-iθq}) = Tr(1) E e^{iθJ}` (proof of thm:mixture). -/
lemma inner_prinUnitary (W : Matrix (Cfg d L) (Cfg d L) ℂ) (A : Finset (Fin L)) (θ : ℝ) :
    ⟪toLp 2 (vecOf W), matRep (unitaryConj A) (prinUnitary θ) (toLp 2 (vecOf W))⟫_ℂ =
      Fintype.card (Cfg d L) * charFun (twoLaw W (prinZ A)) θ := by
  rw [inner_euclidean, matRep_apply, ofLp_toLp, ofLp_toLp, unitaryConj_apply, coe_prinUnitary]
  exact conjRep_prinPoint W A norm_one θ

/-- **thm:mixture, eq:mixture**, for every `d`.  For a unitary `W` on
`(ℂ^d)^{⊗L}` commuting with `g^{⊗L}` for all `g ∈ SU(d)` and a set of sites `A`, there are
finitely many labels `λ_1 ≥ … ≥ λ_d = 0` with `d ∣ |λ|` and weights `w_λ ≥ 0`, `Σ_λ w_λ = 1`, with
`E e^{iθJ} Π_{i<j} sinc((j-i)θ/2) = Σ_λ w_λ Π_{i<j} sinc((λ_i - λ_j + j - i)θ/2)` for all `θ`.
Labels outside `S` have weight `0`. -/
theorem mixture_identity {W : Matrix (Cfg d L) (Cfg d L) ℂ} (hWu : Wᴴ * W = 1)
    (hW : SUInvariant W) (A : Finset (Fin L)) :
    ∃ (S : Finset (Fin d → ℕ)) (w : (Fin d → ℕ) → ℝ),
      (∀ lam ∈ S, IsLabel lam ∧ d ∣ ∑ i, lam i) ∧ (∀ lam, 0 ≤ w lam) ∧ (∀ lam ∉ S, w lam = 0) ∧
      ∑ lam ∈ S, w lam = 1 ∧
      ∀ θ : ℝ, charFun (twoLaw W (prinZ A)) θ * (sincProd (0 : Fin d → ℕ) θ : ℂ) =
        ∑ lam ∈ S, (w lam : ℂ) * (sincProd lam θ : ℂ) := by
  have := twoLaw_prob hWu (prinZ A)
  obtain ⟨n, U, hmin, hexp⟩ := class_expansion (unitaryConj A) (unitaryConj_unitary A)
    (toLp 2 (vecOf W)) (fun g h => class_unitaryConj hW A g h)
  choose lam hlab hdvd hchi using fun i => exists_label A (hmin i)
  obtain ⟨c, hc_def⟩ : ∃ c : Fin n → ℝ, ∀ i,
      c i = ‖(U i).starProjection (toLp 2 (vecOf W))‖ ^ 2 / Module.finrank ℂ (U i) :=
    ⟨_, fun i => rfl⟩
  simp only [← hc_def] at hexp
  have hc : ∀ i, 0 ≤ c i := fun i => by
    rw [hc_def]
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hN : (0 : ℝ) < Fintype.card (Cfg d L) := Nat.cast_pos.2 Fintype.card_pos
  have hN' : (Fintype.card (Cfg d L) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set a : Fin n → ℝ := fun i => c i * weylDim (lam i) / Fintype.card (Cfg d L) with ha_def
  have ha : ∀ i, 0 ≤ a i := fun i =>
    div_nonneg (mul_nonneg (hc i) (weylDim_pos (hlab i).1).le) hN.le
  -- eq:mixture for `θ ≠ 0`, constituent by constituent
  have hne : ∀ θ : ℝ, θ ≠ 0 → charFun (twoLaw W (prinZ A)) θ * (sincProd (0 : Fin d → ℕ) θ : ℂ) =
      ∑ i, (a i : ℂ) * (sincProd (lam i) θ : ℂ) := by
    intro θ hθ
    have h1 := hexp (prinUnitary θ)
    rw [inner_prinUnitary] at h1
    have h3 : (Fintype.card (Cfg d L) : ℂ) * charFun (twoLaw W (prinZ A)) θ *
        alternant 0 (prinPoint d 1 θ) = ∑ i, (c i : ℂ) * alternant (lam i) (prinPoint d 1 θ) := by
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, hchi i _ _ (coe_prinUnitary θ) (prinPoint_prod (one_pow d) θ)]
    have hK : (Fintype.card (Cfg d L) : ℂ) * (pairConst d * (scaleProd d θ : ℂ)) ≠ 0 :=
      mul_ne_zero hN' (mul_ne_zero (pairConst_ne_zero d)
        (Complex.ofReal_ne_zero.2 (scaleProd_ne_zero d hθ)))
    have hsum : ∑ i, (c i : ℂ) * alternant (lam i) (prinPoint d 1 θ) =
        (Fintype.card (Cfg d L) : ℂ) * (pairConst d * (scaleProd d θ : ℂ)) *
          ∑ i, (a i : ℂ) * (sincProd (lam i) θ : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [alternant_prinPoint, one_pow, one_mul, sinProd_eq, ha_def]
      push_cast
      field_simp
    refine mul_left_cancel₀ hK ?_
    rw [← hsum, ← h3, alternant_prinPoint, one_pow, one_mul, sinProd_eq, weylDim_zero]
    push_cast
    ring
  -- and at `θ = 0` by continuity
  have key : ∀ θ : ℝ, charFun (twoLaw W (prinZ A)) θ * (sincProd (0 : Fin d → ℕ) θ : ℂ) =
      ∑ i, (a i : ℂ) * (sincProd (lam i) θ : ℂ) := by
    have hF : Continuous fun θ : ℝ =>
        charFun (twoLaw W (prinZ A)) θ * (sincProd (0 : Fin d → ℕ) θ : ℂ) :=
      continuous_charFun.mul (Complex.continuous_ofReal.comp (continuous_sincProd (0 : Fin d → ℕ)))
    have hG : Continuous fun θ : ℝ => ∑ i, (a i : ℂ) * (sincProd (lam i) θ : ℂ) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_sincProd _))
    exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hF hG fun θ hθ => hne θ hθ)
  refine ⟨univ.image lam, fun k => ∑ i ∈ univ with lam i = k, a i, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨hlab i, hdvd i⟩
  · exact fun k => Finset.sum_nonneg fun i _ => ha i
  · intro k hk
    refine Finset.sum_eq_zero fun i hi => absurd ?_ hk
    rw [← (Finset.mem_filter.1 hi).2]
    exact Finset.mem_image_of_mem lam (Finset.mem_univ i)
  · rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem lam hi)]
    have h0 := key 0
    simp only [charFun_zero, sincProd_zero, Complex.ofReal_one, mul_one, probReal_univ] at h0
    exact_mod_cast h0.symm
  · intro θ
    rw [sum_image_filter_mul]
    exact key θ

/-! ### Part (i): `d = 3` -/

omit [NeZero d] in
/-- For `d = 3` the charge is `q = diag(1, 0, -1)` (thm:mixture (i)). -/
lemma prinSpin_three : prinSpin 3 0 = 1 ∧ prinSpin 3 1 = 0 ∧ prinSpin 3 2 = -1 := by
  simp only [prinSpin]
  norm_num

/-- The three pairs `(1,2), (1,3), (2,3)` of `d = 3`. -/
lemma sincProd_three (lam : Fin 3 → ℕ) (θ : ℝ) :
    sincProd lam θ = Real.sinc (θ * halfWidth lam 0 1) * Real.sinc (θ * halfWidth lam 0 2) *
      Real.sinc (θ * halfWidth lam 1 2) := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [sincProd, Fin.prod_univ_three, h0, h1, h2,
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))), Finset.prod_singleton,
    Finset.prod_singleton, Finset.prod_empty, mul_one, mul_assoc]

/-- For a label `λ = (λ_1, λ_2, 0)` with `a = λ_1 - λ_2`, `b = λ_2`, the half-widths are
`(a+1)/2`, `(b+1)/2`, `(a+b+2)/2` (proof of thm:mixture (i)). -/
lemma sincProd_three_of_label {lam : Fin 3 → ℕ} (h : IsLabel lam) (θ : ℝ) :
    sincProd lam θ = Real.sinc ((((lam 0 - lam 1 : ℕ) : ℝ) + 1) * θ / 2) *
      Real.sinc (((lam 1 : ℝ) + 1) * θ / 2) *
        Real.sinc ((((lam 0 - lam 1 : ℕ) : ℝ) + lam 1 + 2) * θ / 2) := by
  have h2 : lam 2 = 0 := h.2 2 rfl
  have h10 : lam 1 ≤ lam 0 := h.1 (by decide)
  rw [sincProd_three, Nat.cast_sub h10]
  have e1 : θ * halfWidth lam 0 1 = ((lam 0 : ℝ) - lam 1 + 1) * θ / 2 := by
    simp only [halfWidth]
    norm_num
    ring
  have e2 : θ * halfWidth lam 0 2 = ((lam 0 : ℝ) - lam 1 + lam 1 + 2) * θ / 2 := by
    simp only [halfWidth, h2]
    norm_num
    ring
  have e3 : θ * halfWidth lam 1 2 = ((lam 1 : ℝ) + 1) * θ / 2 := by
    simp only [halfWidth, h2]
    norm_num
    ring
  rw [e1, e2, e3]
  ring

/-- **thm:mixture (i)**, in characteristic-function form.  For `d = 3`,
`q = diag(1, 0, -1)` and labels written as `a = λ_1 - λ_2`, `b = λ_2`, there are finitely many
pairs `(a, b)` with `a ≡ b (mod 3)` and weights `w_{ab} ≥ 0`, `Σ w_{ab} = 1`, such that for all `θ`
`E e^{iθJ} sinc(θ/2)² sinc θ = Σ w_{ab} sinc((a+1)θ/2) sinc((b+1)θ/2) sinc((a+b+2)θ/2)`.
This is `J + U_{1/2} + U'_{1/2} + U_1 = U_{(a+1)/2} + U_{(b+1)/2} + U_{(a+b+2)/2}` in law, read on
characteristic functions. -/
theorem mixture_identity_three {W : Matrix (Cfg 3 L) (Cfg 3 L) ℂ} (hWu : Wᴴ * W = 1)
    (hW : SUInvariant W) (A : Finset (Fin L)) :
    ∃ (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ),
      (∀ ab ∈ S, ab.1 % 3 = ab.2 % 3) ∧ (∀ ab, 0 ≤ w ab) ∧ (∀ ab ∉ S, w ab = 0) ∧
      ∑ ab ∈ S, w ab = 1 ∧
      ∀ θ : ℝ, charFun (twoLaw W (prinZ A)) θ *
          ((Real.sinc (θ / 2) * Real.sinc (θ / 2) * Real.sinc θ : ℝ) : ℂ) =
        ∑ ab ∈ S, (w ab : ℂ) * ((Real.sinc (((ab.1 : ℝ) + 1) * θ / 2) *
          Real.sinc (((ab.2 : ℝ) + 1) * θ / 2) *
            Real.sinc (((ab.1 : ℝ) + ab.2 + 2) * θ / 2) : ℝ) : ℂ) := by
  obtain ⟨S, w, hS, hw, -, hsum, hid⟩ := mixture_identity hWu hW A
  let f : (Fin 3 → ℕ) → ℕ × ℕ := fun lam => (lam 0 - lam 1, lam 1)
  refine ⟨S.image f, fun ab => ∑ lam ∈ S with f lam = ab, w lam, ?_, ?_, ?_, ?_, ?_⟩
  · intro ab hab
    obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.1 hab
    obtain ⟨hl, hdvd⟩ := hS lam hlam
    have h2 : lam 2 = 0 := hl.2 2 rfl
    have h10 : lam 1 ≤ lam 0 := hl.1 (by decide)
    rw [Fin.sum_univ_three, h2] at hdvd
    simp only [f]
    omega
  · exact fun ab => Finset.sum_nonneg fun lam _ => hw lam
  · intro ab hab
    refine Finset.sum_eq_zero fun lam hl => absurd ?_ hab
    rw [← (Finset.mem_filter.1 hl).2]
    exact Finset.mem_image_of_mem f (Finset.mem_filter.1 hl).1
  · rw [Finset.sum_fiberwise_of_maps_to (fun lam hl => Finset.mem_image_of_mem f hl), hsum]
  · intro θ
    have hzero : IsLabel (0 : Fin 3 → ℕ) := ⟨fun _ _ _ => le_rfl, fun _ _ => rfl⟩
    have h0 := sincProd_three_of_label hzero θ
    simp only [Pi.zero_apply, Nat.sub_self, Nat.cast_zero, zero_add, one_mul] at h0
    rw [show ((2 : ℝ) * θ / 2) = θ by ring] at h0
    rw [← h0, hid θ, sum_image_filter_mul]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    rw [sincProd_three_of_label (hS lam hlam).1 θ]

end Kpz.Mixture
