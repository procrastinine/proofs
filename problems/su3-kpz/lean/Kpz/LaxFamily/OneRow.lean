import Kpz.Rows.GateRow
import Kpz.CurrentBound.OneRow
import Kpz.LaxFamily.BlockLax
import Kpz.LaxFamily.Assemble
import Kpz.LaxFamily.ChargeConj

/-!
# prop:one-row for every Lax family: the field `one_row`

For a two-eigenvalue Lax family `F` with nonzero charge `y` (def:lax-family), the proof of
prop:one-row, with the changes listed in the proof of thm:lax-family:

* `cur_mem_adjC`: the bond current `j = i[h, 1 ⊗ q]` placed on any two adjacent sites of a window
  lies in the adjoint component `𝒜_I` ("the currents lie in the adjoint isotypic component
  because `y ↦ j_x` is equivariant");
* `lax_TcU_iter_le`: `‖𝒯_I^m Y‖ ≤ (|c_adj| + 2|I|δ)^m ‖Y‖` on `𝒜_I` for the zero-rapidity channel
  (lem:coherent-channel with lem:adjoint-scalar, `chan_iter_adj`);
* `lax_one_row`: **the field `one_row`**: with `ρ = (1+|c_adj|)/2` and `p_s ≥ min(1, C_fr/s²)`,
  `|⟨x_k, T_s(k)^n x_k⟩| ≤ A ρ^n + A α_n` for `A ≥ 2ι`, `s ≥ s₁` and every `k`: the coefficients
  `a_{-1}`, `a_0` are bounded by `ι ρ^n` (`‖x‖² = ι`), and the colligation series by `2ια_n`
  (lem:column with `R₀ = 2` and lem:fresh in the weak form, `Gate.column_pow`, `Gate.pow_fresh`,
  `lax_freshC`).
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.LaxFamily

open Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound

/-! ### Conjugation of bond operators by `g^{⊗r}` -/

section Tp

variable {d m : ℕ} [NeZero d] {g : Matrix (Fin d) (Fin d) ℂ}

lemma tp_conj_loc_loc (hg : gᴴ * g = 1) (hg' : g * gᴴ = 1) (i j : Fin m)
    (a b : Matrix (Fin d) (Fin d) ℂ) :
    (tp g : Matrix (Cfg d m) (Cfg d m) ℂ) * (loc i a * loc j b) * (tp g)ᴴ
      = loc i (g * a * gᴴ) * loc j (g * b * gᴴ) := by
  calc (tp g : Matrix (Cfg d m) (Cfg d m) ℂ) * (loc i a * loc j b) * (tp g)ᴴ
      = loc i (g * a * gᴴ) * ((tp g : Matrix (Cfg d m) (Cfg d m) ℂ) * loc j b) * (tp g)ᴴ := by
        rw [← Matrix.mul_assoc (tp g), tp_loc hg, Matrix.mul_assoc (loc i _)]
    _ = loc i (g * a * gᴴ) * loc j (g * b * gᴴ)
          * ((tp g : Matrix (Cfg d m) (Cfg d m) ℂ) * (tp g)ᴴ) := by
        rw [tp_loc hg]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [tp_unitary hg', Matrix.mul_one]

lemma tp_conj_bondOp (hg : gᴴ * g = 1) (hg' : g * gᴴ = 1) {T : Type*} [Fintype T] (y y' : Fin m)
    (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) :
    (tp g : Matrix (Cfg d m) (Cfg d m) ℂ) * bondOp y y' x' x'' * (tp g)ᴴ
      = bondOp y y' (fun t => g * x' t * gᴴ) (fun t => g * x'' t * gᴴ) := by
  unfold bondOp
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => tp_conj_loc_loc hg hg' y y' _ _

lemma tp_conj_padL (hg : gᴴ * g = 1) (hg' : g * gᴴ = 1) {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ)
    (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) :
    (tp g : Matrix (Cfg d L) (Cfg d L) ℂ) * padL d b L o 2 M * (tp g)ᴴ
      = padL d b L o 2 ((tp g : Matrix (Cfg d 2) (Cfg d 2) ℂ) * M * (tp g)ᴴ) := by
  obtain ⟨x', x'', rfl⟩ : ∃ x' x'' : (Fin 2 → Lt d) → Matrix (Fin d) (Fin d) ℂ,
      M = bondOp (0 : Fin 2) 1 x' x'' := ⟨_, _, bond_decomp M⟩
  rw [padL_bondOp hL, tp_conj_bondOp hg hg', tp_conj_bondOp hg hg', padL_bondOp hL]

end Tp

/-! ### The currents lie in the adjoint component -/

section Adj

variable {N n : ℕ} [NeZero n] (S : Setting N n)

lemma tp_grp_unitary {r : ℕ} (γ : FreeGroup (Fin N → ℝ)) :
    ((tp (S.V.grp γ) : Matrix (Cfg n r) (Cfg n r) ℂ))ᴴ * tp (S.V.grp γ) = 1 := by
  rw [tp_conjTranspose, tp_mul, Rep.grp_unitary', tp_one]

/-- The padded bond `h` is invariant under `π_V(γ)^{⊗r}`. -/
lemma tp_conj_padL_h {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (γ : FreeGroup (Fin N → ℝ)) :
    (tp (S.V.grp γ) : Matrix (Cfg n L) (Cfg n L) ℂ) * padL n b L o 2 (toCfg S.h)
      * (tp (S.V.grp γ))ᴴ = padL n b L o 2 (toCfg S.h) := by
  rw [tp_conj_padL (Rep.grp_unitary' _ γ) (Rep.grp_unitary _ γ) hL, tp_two, toCfg_conjTranspose,
    ← toCfg_mul, ← toCfg_mul, (h_comm_grp S γ).eq, Matrix.mul_assoc, conjTranspose_kron,
    ← mul_kronecker_mul, Rep.grp_unitary, one_kronecker_one, Matrix.mul_one]

lemma loc_act_mem_adjC {r : ℕ} (j : Fin r) (y : Fin N → ℝ) : loc j (S.V.act y) ∈ adjC S r := by
  let Φ : (Fin 1 → Fin N → ℂ) →ₗ[ℂ] Matrix (Cfg n r) (Cfg n r) ℂ :=
    (locL j).comp (S.V.lc.comp (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => Fin N → ℂ) 0))
  have hΦ : IsAdjEqv S r Φ := by
    intro γ z
    show loc j (S.V.lc (adGrp S.𝔤 γ *ᵥ z 0))
      = (tp (S.V.grp γ) : Matrix (Cfg n r) (Cfg n r) ℂ) * loc j (S.V.lc (z 0))
        * (tp (S.V.grp γ))ᴴ
    rw [tp_loc (Rep.grp_unitary' _ γ), Matrix.mul_assoc, tp_unitary (Rep.grp_unitary _ γ),
      Matrix.mul_one, Rep.grp_lc]
  have e : loc j (S.V.act y) = Φ (fun _ e => (y e : ℂ)) := by
    rw [Rep.act_eq_lc]; rfl
  rw [e]
  exact ⟨1, Φ, hΦ, _, rfl⟩

/-- **The bond current lies in the adjoint component**: `j = i[h, 1 ⊗ π_V(y)]` placed on the
sites `o, o+1` of a window of `L` sites. -/
theorem cur_mem_adjC {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) (y : Fin N → ℝ) :
    padL n b L o 2 ((bondOf S).jcur2 (S.V.act y)) ∈ adjC S L := by
  set H := padL n b L o 2 (toCfg S.h) with hH
  have hcomm : ∀ γ : FreeGroup (Fin N → ℝ),
      (tp (S.V.grp γ) : Matrix (Cfg n L) (Cfg n L) ℂ) * H = H * tp (S.V.grp γ) := fun γ => by
    calc (tp (S.V.grp γ) : Matrix (Cfg n L) (Cfg n L) ℂ) * H
        = tp (S.V.grp γ) * H * ((tp (S.V.grp γ))ᴴ * tp (S.V.grp γ)) := by
          rw [tp_grp_unitary, Matrix.mul_one]
      _ = H * tp (S.V.grp γ) := by
          rw [← Matrix.mul_assoc, hH, tp_conj_padL_h S hL b γ]
  let Lm : Matrix (Cfg n L) (Cfg n L) ℂ →ₗ[ℂ] Matrix (Cfg n L) (Cfg n L) ℂ :=
    Complex.I • (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)
  have hLm : ∀ Y, Lm Y = Complex.I • (H * Y - Y * H) := fun Y => by
    simp only [Lm, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
  have hj : (bondOf S).jcur2 (S.V.act y)
      = Complex.I • (toCfg S.h * loc 1 (S.V.act y) - loc 1 (S.V.act y) * toCfg S.h) := rfl
  have e : padL n b L o 2 ((bondOf S).jcur2 (S.V.act y))
      = Lm (loc (⟨o + 1, by omega⟩ : Fin L) (S.V.act y)) := by
    rw [hLm, hj, map_smul, map_sub, padL_mul hL, padL_mul hL,
      padL_loc hL b (1 : Fin 2) ⟨o + 1, by omega⟩ (by simp)]
  rw [e]
  refine adjC_map Lm (fun γ Y => ?_) (loc_act_mem_adjC S _ y)
  rw [hLm, hLm]
  have hcomm' : H * (tp (S.V.grp γ) : Matrix (Cfg n L) (Cfg n L) ℂ)ᴴ
      = (tp (S.V.grp γ))ᴴ * H := by
    have := congrArg conjTranspose (hcomm γ)
    rwa [conjTranspose_mul, conjTranspose_mul, show Hᴴ = H by
      rw [hH, ← padL_conjTranspose hL, toCfg_conjTranspose, S.h_herm]] at this
  have e1 : H * ((tp (S.V.grp γ) : Matrix (Cfg n L) (Cfg n L) ℂ) * Y * (tp (S.V.grp γ))ᴴ)
      = tp (S.V.grp γ) * (H * Y) * (tp (S.V.grp γ))ᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm γ, Matrix.mul_assoc _ H Y]
  have e2 : (tp (S.V.grp γ) : Matrix (Cfg n L) (Cfg n L) ℂ) * Y * (tp (S.V.grp γ))ᴴ * H
      = tp (S.V.grp γ) * (Y * H) * (tp (S.V.grp γ))ᴴ := by
    rw [Matrix.mul_assoc (_ * Y), ← hcomm', ← Matrix.mul_assoc, Matrix.mul_assoc _ Y H]
  rw [e1, e2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

end Adj

/-! ### The channel on the adjoint component -/

section Chan

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
  [NeZero n]

lemma laxFrame_chan_univ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {A : Rep S.𝔤 α}
    (G : Gate α n) {κX c Ws Cdeg : ℝ} (hG : G.R = Rof A κX c Ws 0) (hκ : 0 ≤ κX) (hW : 0 < Ws)
    (hZ : Zof A κX c * Zof A κX c = (Ws : ℂ) • 1) (Fl : LaxData.Filtration A Cdeg) {r : ℕ}
    (Y : Matrix (Cfg n r) (Cfg n r) ℂ) :
    (laxFrame G hG hκ hW hZ Fl r).chan univ (siteHom α (Cfg n r) Y)
      = siteHom α (Cfg n r) (G.TcU Y) := by
  rw [laxFrame_chan_siteHom]
  have e : (lI r).filter (· ∈ (univ : Finset (Fin r))) = lI r :=
    List.filter_eq_self.2 fun _ _ => by simp
  rw [e]
  rfl

/-- `‖𝒯_I^m Y‖ ≤ (|c_adj| + 2rδ)^m ‖Y‖` on `𝒜_I` for the zero-rapidity channel of a Lax family,
given the coherent bound with constant `δ` (lem:coherent-channel with lem:adjoint-scalar). -/
theorem lax_TcU_iter_le (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0)
    {s : ℕ} (hs : 1 ≤ s) {θ : Fin N → ℝ} {δ : ℝ} (hcoh : IsCoh S (laxGate F hF.r1 s hs 0) θ δ)
    {r : ℕ} {Y : Matrix (Cfg n r) (Cfg n r) ℂ} (hY : Y ∈ adjC S r) (m : ℕ) :
    have := nonempty_aux F hF.r4 hs
    hn (((laxGate F hF.r1 s hs 0).TcU)^[m] Y) ≤ (|cadj S θ| + 2 * (r * δ)) ^ m * hn Y := by
  have := nonempty_aux F hF.r4 hs
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd (funext fun i => i.elim0) hy
    · exact h
  obtain ⟨Cdeg, Cabs, hR5⟩ := hF.r5
  obtain ⟨-, Fl, -⟩ := hR5 s hs
  have hG : (laxGate F hF.r1 s hs 0).R = Rof (F.aux s) F.κX (F.c s) (F.W s) 0 := rfl
  have hGc : ∀ γ, Commute ((F.aux s).grp γ ⊗ₖ S.V.grp γ) (laxGate F hF.r1 s hs 0).R :=
    fun γ => Rof_comm_grp (F.aux s) _ _ _ 0 γ
  have h := chan_iter_adj (laxGate F hF.r1 s hs 0) hG hF.κX_pos.le (hF.r1 s hs).1 (hF.r1 s hs).2
    Fl hGc hcoh hN (siteHom_mem_adjA (α := ι s) hY) m
  have hit : ∀ k : ℕ, ((laxFrame (laxGate F hF.r1 s hs 0) hG hF.κX_pos.le (hF.r1 s hs).1
      (hF.r1 s hs).2 Fl r).chan univ)^[k] (siteHom (ι s) (Cfg n r) Y)
      = siteHom (ι s) (Cfg n r) (((laxGate F hF.r1 s hs 0).TcU)^[k] Y) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact laxFrame_chan_univ (laxGate F hF.r1 s hs 0) hG hF.κX_pos.le (hF.r1 s hs).1
        (hF.r1 s hs).2 Fl _
  rw [hit, hn_siteHom, hn_siteHom] at h
  have hc : 0 < Real.sqrt (Fintype.card (ι s)) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  nlinarith [h, hc]

end Chan

/-! ### The anchored current of a bond -/

section BondCur

variable {d : ℕ} [NeZero d] (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ}

/-- `𝖲^{-1}𝗑 = j_{-1}/√χ`. -/
lemma bond_xa_eq : Sh (-1) (η.xv q) = (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jv q (-1) := by
  rw [Bond.xv_eq, map_smul, Bond.Sh_jv, zero_add]

/-- The anchored current `𝖲^{-1}𝗑 ∈ 𝒦_f`. -/
lemma bond_xa_mem (hc : η.Conserves q) : Sh (-1) (η.xv q) ∈ Fibre.Kf d := by
  rw [bond_xa_eq]
  refine Fibre.mem_Kf_of ?_ fun w hw => ?_
  · refine Submodule.smul_mem _ _ (HL_mono (fun x hx => ?_) (Bond.jv_mem (-1)))
    simp only [Iv, Set.mem_ofPred_eq, Set.mem_Iic] at hx ⊢; push_cast at hx; omega
  · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hw
    have h1 : (η.jv q (-1) : Word d → ℂ) w ≠ 0 := fun h => hw (by rw [h, mul_zero])
    have h2 := (Bond.jv_support hc h1).2.2
    rw [show (-1 : ℤ) + 1 = 0 by norm_num] at h2
    exact Finsupp.mem_support_iff.1 h2

lemma bond_xa_noOneSite (hc : η.Conserves q) : NoOneSite 0 (Sh (-1) (η.xv q)) := by
  intro a ha
  rw [bond_xa_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Bond.jv_noOneSite hc (-1) 0 a ha,
    mul_zero]

/-- `x_k = e^{ik} 𝖲^{-1}𝗑`. -/
lemma bond_coe_xk (hc : η.Conserves q) (k : ℝ) :
    ((η.xk q k : Fibre.Kf d) : Hs d) = Fibre.ph k 1 • Sh (-1) (η.xv q) := by
  unfold Bond.xk
  rw [Fibre.coe_fibK]
  conv_lhs => rw [← Fibre.Sh_Sh_neg 1 (η.xv q)]
  rw [Fibre.fib_Sh, Fibre.fib_of_Kf k (bond_xa_mem η hc)]

/-- The matrix of `𝖲^m𝗑` on a window `[b, b+L-1]` containing the bond `{m, m+1}`. -/
lemma toMat_Sh_bond_xv {L o : ℕ} (b m : ℤ) (hm : m = b + o) :
    toMat b L (Sh m (η.xv q))
      = (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • padL d b L o 2 (η.jcur2 q) := by
  subst hm
  rw [Bond.xv_eq, map_smul, toMat_smul, Bond.jv, Sh_emb, zero_add, padL_apply]

lemma norm_Sh_bond_xv (hqH : qᴴ = q) (hq0 : q ≠ 0) (m : ℤ) :
    ‖Sh m (η.xv q)‖ = Real.sqrt (η.iota q) := by
  rw [LinearIsometryEquiv.norm_map, ← Bond.norm_xv_sq hqH hq0, Real.sqrt_sq (norm_nonneg _)]

end BondCur

/-! ### The field `one_row` -/

section OneRowField

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
  [NeZero n]

/-- The local estimate needed for each of the two overlapping positions of a current.
The additive error allows for a current which is only an approximate eigenvector. -/
theorem near_current_of_iter {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : Gate α n) (η : Bond n) {q : Matrix (Fin n) (Fin n) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (t k : ℕ) {a e : ℝ}
    (hit : let Y := toMat (-((2 : ℕ) : ℤ) + 1) (2 + k) (Sh ((k : ℤ) - 1) (η.xv q))
           nrmA ((G.TcU)^[t] Y) ≤ a * nrmA Y + e) :
    ‖⟪Sh (-1) (η.xv q), (G.Trow ^ t) (Sh ((k : ℤ) - 1) (η.xv q))⟫_ℂ‖ ≤
      η.iota q * a + Real.sqrt (η.iota q) * e := by
  have hO : Sh (-1) (η.xv q) ∈ HL (Iv (-((2 : ℕ) : ℤ) + 1) 2) := by
    have := Sh_mem_HL (Bond.xv_mem (η := η) (q := q)) (-1)
    rwa [show (0 : ℤ) + -1 = -((2 : ℕ) : ℤ) + 1 by norm_num] at this
  have hx : Sh ((k : ℤ) - 1) (η.xv q) ∈ HL (Iv ((k : ℤ) - 1) 2) := by
    have := Sh_mem_HL (Bond.xv_mem (η := η) (q := q)) ((k : ℤ) - 1)
    rwa [zero_add] at this
  rw [inner_pow_local G le_rfl hO hx t]
  refine (pair_le _ _).trans ?_
  have hnr : ∀ (v : Hs n) (hv : v ∈ HL (Iv (-((2 : ℕ) : ℤ) + 1) (2 + k))),
      nrmA (toMat (-((2 : ℕ) : ℤ) + 1) (2 + k) v) = ‖v‖ := fun v hv => by
    rw [← norm_emb (-((2 : ℕ) : ℤ) + 1), emb_eq_of_mem hv]
  have hO' : Sh (-1) (η.xv q) ∈ HL (Iv (-((2 : ℕ) : ℤ) + 1) (2 + k)) :=
    HL_mono (fun z hz => by simp only [Iv, Set.mem_ofPred_eq] at hz ⊢; omega) hO
  have hx' : Sh ((k : ℤ) - 1) (η.xv q) ∈ HL (Iv (-((2 : ℕ) : ℤ) + 1) (2 + k)) :=
    HL_mono (fun z hz => by simp only [Iv, Set.mem_ofPred_eq] at hz ⊢; push_cast at hz ⊢; omega) hx
  rw [hnr _ hO', norm_Sh_bond_xv η hqH hq0]
  dsimp only at hit
  rw [hnr _ hx', norm_Sh_bond_xv η hqH hq0] at hit
  refine (mul_le_mul_of_nonneg_left hit (Real.sqrt_nonneg _)).trans_eq ?_
  have hsq : Real.sqrt (η.iota q) * Real.sqrt (η.iota q) = η.iota q :=
    Real.mul_self_sqrt (by rw [← Bond.norm_xv_sq hqH hq0]; positivity)
  linear_combination a * hsq

/-- A bound on the two overlapping coefficients, together with the fresh-register
estimate on the stacked gate, gives a bound in the momentum fibre. -/
theorem row_power_from_near {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : Gate α n) (η : Bond n) {q : Matrix (Fin n) (Fin n) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hc : η.Conserves q) (k : ℝ) (t : ℕ) {a B : ℝ}
    (hα : 0 ≤ a) (hfr' : FreshC (G.pow t).R a ∧ FreshC (G.pow t).Rᴴ a)
    (hnear : ∀ j : ℕ, j ≤ 1 → ‖⟪Sh (-1) (η.xv q), (G.Trow ^ t)
      (Sh ((j : ℤ) - 1) (η.xv q))⟫_ℂ‖ ≤ B) :
    ‖⟪η.xk q k, (Fibre.fibOp (G.Trow ^ t) k) (η.xk q k)⟫_ℂ‖ ≤ B + B + 2 * a * η.iota q := by
  have hι : 0 ≤ η.iota q := by rw [← Bond.norm_xv_sq hqH hq0]; positivity
  set X := η.xv q with hXdef
  have hXa := bond_xa_mem η hc
  have hX : X ∈ HL (Iv 0 2) := Bond.xv_mem
  set xa : Fibre.Kf n := ⟨Sh (-1) X, hXa⟩ with hxadef
  have hxk : η.xk q k = Fibre.ph k 1 • xa := Subtype.ext (bond_coe_xk η hc k)
  have e : ⟪η.xk q k, (Fibre.fibOp (G.Trow ^ t) k) (η.xk q k)⟫_ℂ
      = conj (Fibre.ph k 1) * ⟪xa, (Fibre.fibOp (G.Trow ^ t) k) (η.xk q k)⟫_ℂ := by
    nth_rewrite 1 [hxk]
    exact inner_smul_left (𝕜 := ℂ) xa _ (Fibre.ph k 1)
  rw [e, norm_mul, RCLike.norm_conj, Fibre.norm_ph, one_mul]
  have hsq : Real.sqrt (η.iota q) * Real.sqrt (η.iota q) = η.iota q := Real.mul_self_sqrt hι
  refine G.norm_inner_fibre_power_le k t hX (bond_coe_xk η hc k) fun ζ hζ => ?_
  have hOm : Sh (-1) X ∈ HL (Iv (-((1 : ℕ) : ℤ)) (1 + 1)) := by
    have := Sh_mem_HL hX (-1)
    rwa [show (0 : ℤ) + -1 = -((1 : ℕ) : ℤ) by norm_num] at this
  have hOe : emb (-((1 : ℕ) : ℤ)) (1 + 1) (toMat (-((1 : ℕ) : ℤ)) (1 + 1) (Sh (-1) X))
      = Sh (-1) X := emb_eq_of_mem hOm
  have hMe : emb 0 2 ((((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jcur2 q) = X := by
    rw [emb_smul]; rfl
  have hM0 : (siteMU (0 : Fin 2)).ptr ((((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jcur2 q) = 0 := by
    rw [(siteMU (0 : Fin 2)).ptr_smul, Bond.ptr_jcur2_left hc, smul_zero]
  have hM1 : (siteMU (1 : Fin 2)).ptr ((((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jcur2 q) = 0 := by
    rw [(siteMU (1 : Fin 2)).ptr_smul, Bond.ptr_jcur2_right, smul_zero]
  obtain ⟨g, hg, hgb⟩ := G.column_pow t 1 hα hfr'.1 hfr'.2
    (toMat (-((1 : ℕ) : ℤ)) (1 + 1) (Sh (-1) X)) (ptr_last_toMat hXa)
    (ptrLeft_toMat hXa (bond_xa_noOneSite η hc)) _ hM0 hM1 hζ
  rw [hOe, hMe] at hg
  refine ⟨g, hg, ?_⟩
  have hnO : nrmA (toMat (-((1 : ℕ) : ℤ)) (1 + 1) (Sh (-1) X)) = Real.sqrt (η.iota q) := by
    rw [← norm_emb, hOe, norm_Sh_bond_xv η hqH hq0]
  have hnM : nrmA ((((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jcur2 q) = Real.sqrt (η.iota q) := by
    rw [← norm_emb (0 : ℤ), hMe, ← Bond.norm_xv_sq hqH hq0, Real.sqrt_sq (norm_nonneg _)]
  rw [hnO, hnM, Nat.cast_one, Real.sqrt_one] at hgb
  have h1 := hnear 0 (by norm_num)
  have h2 := hnear 1 le_rfl
  rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num] at h1
  rw [show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by norm_num] at h2
  have hgb' : ‖g‖ ≤ 2 * a * η.iota q := by
    refine hgb.trans (le_of_eq ?_)
    rw [mul_assoc, mul_assoc, hsq]; ring
  exact add_le_add (add_le_add h1 h2) hgb'

/-- The coefficients `a_m = ⟨𝖲^{-1}𝗑, T^n 𝖲^m 𝗑⟩`, `m ∈ {-1, 0}`, of a Lax family: `|a_m| ≤ ι ρ'^n`
with `ρ' = |c_adj| + 6δ` (proof of prop:one-row). -/
theorem lax_near_coef_le (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0)
    {s : ℕ} (hs : 1 ≤ s) {θ : Fin N → ℝ} {δ : ℝ} (hcoh : IsCoh S (laxGate F hF.r1 s hs 0) θ δ)
    (t : ℕ) {k : ℕ} (hk : k ≤ 1) :
    haveI := nonempty_aux F hF.r4 hs
    ‖⟪Sh (-1) ((bondOf S).xv (S.V.act y)),
        ((laxGate F hF.r1 s hs 0).Trow ^ t) (Sh ((k : ℤ) - 1) ((bondOf S).xv (S.V.act y)))⟫_ℂ‖
      ≤ (bondOf S).iota (S.V.act y) * (|cadj S θ| + 2 * (3 * δ)) ^ t := by
  have := nonempty_aux F hF.r4 hs
  set G := laxGate F hF.r1 s hs 0
  set η := bondOf S
  set q := S.V.act y
  have hqH : qᴴ = q := S.V.act_herm y
  have hq0 : q ≠ 0 := S.V.act_ne_zero S.cV_pos y hy
  have hδ : 0 ≤ δ := hcoh.1
  have hY := toMat_Sh_bond_xv η (q := q) (L := 2 + k) (o := k) (-((2 : ℕ) : ℤ) + 1) ((k : ℤ) - 1)
    (by push_cast; ring)
  have hYm : toMat (-((2 : ℕ) : ℤ) + 1) (2 + k) (Sh ((k : ℤ) - 1) (η.xv q)) ∈ adjC S (2 + k) := by
    rw [hY]; exact Submodule.smul_mem _ _ (cur_mem_adjC S (by omega) _ y)
  have hit := lax_TcU_iter_le F hF hy hs hcoh hYm t
  refine (near_current_of_iter G η hqH hq0 t k (a := (|cadj S θ| + 2 * (3 * δ)) ^ t)
    (e := 0) ?_).trans_eq (by rw [mul_zero, add_zero])
  dsimp only
  rw [add_zero, nrmA_eq, nrmA_eq, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (hit.trans (mul_le_mul_of_nonneg_right ?_ (hn_nonneg _)))
    (Real.sqrt_nonneg _)
  refine pow_le_pow_left₀ (by positivity) ?_ t
  have : ((2 + k : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show 2 + k ≤ 3 by omega)
  nlinarith

/-- **The field `one_row` for a Lax family** (eq:one-row-datum; prop:one-row with the changes in
the proof of thm:lax-family), at every `k`: with `ρ = (1+|c_adj|)/2 < 1`, `C_fr` of (R7) and some
`s₁`, `|⟨x_k, T_s(k)^t x_k⟩| ≤ Aρ^t + Aα_t` for every `A ≥ 2ι`, `s ≥ s₁` and every `p_s` with
`min(1, C_fr/s²) ≤ p_s ≤ 1`, `α_t = 1 - (1-p_s)^t`. -/
theorem lax_one_row (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0) :
    ∃ ρ Cfr : ℝ, ∃ s1 : ℕ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ Cfr ∧ 1 ≤ s1 ∧
      ∀ (A : ℝ) (p : ℕ → ℝ), 2 * (bondOf S).iota (S.V.act y) ≤ A →
      ∀ (s t : ℕ) (k : ℝ), s1 ≤ s → min 1 (Cfr / (s : ℝ) ^ 2) ≤ p s → p s ≤ 1 →
        ‖⟪(bondOf S).xk (S.V.act y) k,
          (laxRow F hF 0 k s ^ t) ((bondOf S).xk (S.V.act y) k)⟫_ℂ‖
          ≤ A * ρ ^ t + A * (1 - (1 - p s) ^ t) := by
  obtain ⟨θ, Ccoh, ξ, ω, h4, hadj⟩ := hF.r4
  have hc1 := abs_cadj_lt hadj
  obtain ⟨Cfr, hCfr, hfr⟩ := lax_freshC F hF.r1 hF.r4 hF.r7
  set c := |cadj S θ| with hcdef
  have hc0 : 0 ≤ c := abs_nonneg _
  have h1c : 0 < 1 - c := by linarith
  refine ⟨(1 + c) / 2, Cfr, max 1 ⌈(12 * |Ccoh| / (1 - c)) ^ 2⌉₊, by positivity, by linarith,
    hCfr, le_max_left _ _, ?_⟩
  intro A p hA s t k hs hp1 hp2
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have := nonempty_aux F hF.r4 hs1
  set G := laxGate F hF.r1 s hs1 0 with hGdef
  set η := bondOf S with hηdef
  set q := S.V.act y with hqdef
  have hqH : qᴴ = q := S.V.act_herm y
  have hq0 : q ≠ 0 := S.V.act_ne_zero S.cV_pos y hy
  have hc : η.Conserves q := bondOf_conserves S y hy
  obtain ⟨hξ, hω, hb⟩ := h4 s hs1
  have hcoh : IsCoh S G θ (|Ccoh| / Real.sqrt s) := isCoh_of_nsq G θ hξ hω hs1 hb
  set δ := |Ccoh| / Real.sqrt s with hδdef
  have hδ : 0 ≤ δ := hcoh.1
  have hρ0 : c + 2 * (3 * δ) ≤ (1 + c) / 2 := by
    have hspos : 0 < Real.sqrt s := Real.sqrt_pos.2 (by exact_mod_cast hs1)
    have hsK : (12 * |Ccoh| / (1 - c)) ^ 2 ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hs)
    have hK := Real.abs_le_sqrt hsK
    rw [abs_of_nonneg (by positivity)] at hK
    have h12 : 12 * |Ccoh| ≤ Real.sqrt s * (1 - c) := (div_le_iff₀ h1c).1 hK
    have h12' : 12 * δ ≤ 1 - c := by
      rw [hδdef, ← mul_div_assoc, div_le_iff₀ hspos]; linarith
    linarith
  have hι : 0 ≤ η.iota q := by rw [← Bond.norm_xv_sq hqH hq0]; positivity
  have hp0 : 0 ≤ p s := (le_min zero_le_one (by positivity)).trans hp1
  have hα : 0 ≤ 1 - (1 - p s) ^ t := by
    have : (1 - p s) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  obtain ⟨hF1, hF2⟩ := hfr s hs1
  have hfr' := G.pow_fresh hp0 hp2 (hF1.mono hp1) (hF2.mono hp1) t
  have hfib : Fibre.Fibred k G.Trow := by
    obtain ⟨hfibs, -, -⟩ := lax_rows F hF.r1 hF.r4 hF.r5 hs1
    have e1 : ((laxFam F hF.r1 hF.r4).G s).Trow = G.Trow :=
      laxFam_transport (fun _ _ _ _ G => G.Trow) F hF.r1 hF.r4 hs1
    rw [← e1]; exact (hfibs k).1
  rw [laxRow_of F hF 0 k hs1, Gate.Tf, ← Fibre.fibOp_pow hfib]
  refine (row_power_from_near G η hqH hq0 hc k t hα hfr'
    (fun _ hj => lax_near_coef_le F hF hy hs1 hcoh t hj)).trans ?_
  have hpow : (c + 2 * (3 * δ)) ^ t ≤ ((1 + c) / 2) ^ t :=
    pow_le_pow_left₀ (by positivity) hρ0 t
  have hρt : 0 ≤ ((1 + c) / 2) ^ t := by positivity
  have h3 := mul_le_mul_of_nonneg_left hpow hι
  nlinarith [mul_le_mul_of_nonneg_right hA hρt, mul_le_mul_of_nonneg_right hA hα]

end OneRowField

end Kpz.LaxFamily
