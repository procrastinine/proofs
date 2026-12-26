import Kpz.Rows.GateColumn
import Kpz.Rows.Merge
import Kpz.CurrentBound.Gram
import Kpz.Fibre.Abel

/-!
# lem:column and the fibre of the current for the row of an arbitrary gate

For a gate `G` on `Aux ⊗ ℂ^d` and a bond vector `X = emb_{[0,1]} M`, `M` a two-site operator with
vanishing partial traces over both sites (the current of any bond, lem:lf-current):

* `bond_decomp`: every two-site operator is `Σ_t x'_t ⊗ x''_t`;
* `Gate.inner_pow_colCoef`: `⟨O, T^n 𝖲^m X⟩ = a_m` is the coefficient `colCoef` of the stacked gate
  `G.pow n` (lem:row-powers with lem:row-basic(iv));
* `Gate.column_pow` (**lem:column, the disc bound**): if the two fresh maps of `G.pow n` have
  squared norm at most `a`, then `|Σ_{m≥1} a_m ζ^m| ≤ 2a√R ‖O‖ ‖M‖` on the open unit disc;
* `Gate.wf_pow_anchor`, `Gate.norm_inner_pow_anchor_le`: for `x_k = e^{ik}𝖲^{-1}X`,
  `⟨J o, T^n J 𝖲^{-1}X⟩ = a_{-1} + ζ a_0 + ζ Σ_{m≥1} a_m ζ^m` (the coefficients `m ≤ -2` vanish),
  so a bound for `|a_{-1}| + |a_0| + |Σ_{m≥1} a_m ζ^m|` on the open disc bounds
  `⟨o, T(k)^n x_k⟩` at every `k`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Filter Topology Matrix
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.Fibre Kpz.Setting Kpz.Lax Kpz.CurrentBound

variable {d : ℕ} [NeZero d]

/-! ### Two-site operators as sums of products -/

lemma loc0_mul_loc1 (a b : Matrix (Fin d) (Fin d) ℂ) :
    (loc (0 : Fin 2) a * loc (1 : Fin 2) b : Matrix (Cfg d 2) (Cfg d 2) ℂ) = tpv ![a, b] := by
  rw [← tpv_update_one, ← tpv_update_one, tpv_mul]
  congr 1
  funext j
  fin_cases j <;> simp

/-- Every two-site operator is a sum of products `x'_t ⊗ x''_t`. -/
theorem bond_decomp (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) :
    M = ∑ v : Fin 2 → Lt d, loc (0 : Fin 2) (cf v M • fL (v 0)) * loc (1 : Fin 2) (fL (v 1)) := by
  conv_lhs => rw [← complete M]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [loc_smul, smul_mul_assoc, loc0_mul_loc1]
  unfold Fv
  congr 2
  funext j
  fin_cases j <;> rfl

/-- A two-site operator with vanishing partial traces over both sites is `Σ_t x'_t ⊗ x''_t` with
traceless `x'_t`, `x''_t`. -/
theorem bond_decomp_tl (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) (h0 : (siteMU (0 : Fin 2)).ptr M = 0)
    (h1 : (siteMU (1 : Fin 2)).ptr M = 0) :
    ∃ x' x'' : (Fin 2 → Lt d) → Matrix (Fin d) (Fin d) ℂ,
      (∀ t, trace (x' t) = 0) ∧ (∀ t, trace (x'' t) = 0) ∧ M = bondOp (0 : Fin 2) 1 x' x'' := by
  have hM := bond_decomp M
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h0' : (siteMU (0 : Fin 2)).ptr (∑ v : Fin 2 → Lt d,
      loc (0 : Fin 2) (cf v M • fL (v 0)) * loc (1 : Fin 2) (fL (v 1))) = 0 := by
    rw [← hM]; exact h0
  have h1' : (siteMU (1 : Fin 2)).ptr (∑ v : Fin 2 → Lt d,
      loc (0 : Fin 2) (cf v M • fL (v 0)) * loc (1 : Fin 2) (fL (v 1))) = 0 := by
    rw [← hM]; exact h1
  exact ⟨fun v => tl (cf v M • fL (v 0)), fun v => tl (fL (v 1)), fun _ => trace_tl _,
    fun _ => trace_tl _, hM.trans (tl_rep h01 _ _ h0' h1')⟩

/-! ### The coefficients `a_m`, `m ≥ 0`, as finite-volume coefficients -/

lemma padL_bondOp {L o : ℕ} (hL : o + 2 ≤ L) (b : ℤ) {T : Type*} [Fintype T]
    (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) :
    padL d b L o 2 (bondOp (0 : Fin 2) 1 x' x'')
      = bondOp (⟨o, by omega⟩ : Fin L) ⟨o + 1, by omega⟩ x' x'' := by
  unfold bondOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [padL_mul hL, padL_loc hL b 0 ⟨o, by omega⟩ (by simp), padL_loc hL b 1 ⟨o + 1, by omega⟩ (by simp)]

namespace Gate

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] (G : Gate β d)

/-- `⟨O, T^n 𝖲^m X⟩` for `O` on `[-R, 0]` and the bond vector `X = Σ_t x'_t ⊗ x''_t` on `{0, 1}`
is the coefficient `colCoef` of the stacked gate `G.pow n` (lem:row-powers). -/
theorem inner_pow_colCoef (n R m : ℕ) (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    {T : Type*} [Fintype T] (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) :
    ⟪emb (-(R : ℤ)) (R + 1) O,
        (G.Trow ^ n) (Sh (m : ℤ) (emb 0 2 (bondOp (0 : Fin 2) 1 x' x'')))⟫_ℂ
      = (G.pow n).colCoef R O x' x'' m := by
  have hOI : emb (-(R : ℤ)) (R + 1) O ∈ HL (Iv (-(R : ℤ)) (R + 1 + (m + 1))) :=
    HL_mono (fun y hy => by
      simp only [Iv, Set.mem_ofPred_eq] at hy ⊢; push_cast at hy ⊢; omega) (emb_mem _ _)
  have hxI : Sh (m : ℤ) (emb 0 2 (bondOp (0 : Fin 2) 1 x' x''))
      ∈ HL (Iv (-(R : ℤ)) (R + 1 + (m + 1))) := by
    rw [Sh_emb, zero_add]
    exact HL_mono (fun y hy => by
      simp only [Iv, Set.mem_ofPred_eq] at hy ⊢; push_cast at hy ⊢; omega) (emb_mem _ _)
  have hO := toMat_eq_padR (m + 1) (emb_mem (-(R : ℤ)) O)
  rw [toMat_emb, padR_eq] at hO
  have hX : toMat (-(R : ℤ)) (R + 1 + (m + 1)) (Sh (m : ℤ) (emb 0 2 (bondOp (0 : Fin 2) 1 x' x'')))
      = bondOp (⟨R + m, by omega⟩ : Fin (R + 1 + (m + 1))) ⟨R + m + 1, by omega⟩ x' x'' := by
    rw [← padL_bondOp (L := R + 1 + (m + 1)) (o := R + m) (by omega) (-(R : ℤ)), padL_apply,
      Sh_emb]
    congr 2
    push_cast; ring
  conv_lhs => rw [← emb_eq_of_mem hOI, ← emb_eq_of_mem hxI, hO, hX]
  rw [G.inner_Trow_pow_emb, colCoef, ← Gate.TcU_pow]

/-- **lem:column, the disc bound, for the row of any gate**: `O` on `[-R, 0]` with a traceless
letter at `0` in every word (`hO`) and without one-site part (`hO1`), `M` a two-site operator
with vanishing partial traces, and `a` a bound for the squared norms of the two fresh maps of
the stacked gate `G.pow n` (lem:fresh). Then `Σ_{m≥1} ⟨O, T^n 𝖲^m X⟩ ζ^m`, `X = emb_{[0,1]} M`,
converges on the open unit disc, with sum at most `2a√R ‖O‖ ‖M‖`. -/
theorem column_pow (n R : ℕ) {a : ℝ} (ha : 0 ≤ a) (hU : FreshC (G.pow n).R a)
    (hU' : FreshC (G.pow n).Rᴴ a) (O : Matrix (Cfg d (R + 1)) (Cfg d (R + 1)) ℂ)
    (hO : (siteMU (Fin.last R)).ptr O = 0) (hO1 : ptrLeft O R = 0)
    (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) (hM0 : (siteMU (0 : Fin 2)).ptr M = 0)
    (hM1 : (siteMU (1 : Fin 2)).ptr M = 0) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    ∃ g : ℂ, HasSum (fun m : ℕ => ⟪emb (-(R : ℤ)) (R + 1) O,
        (G.Trow ^ n) (Sh ((m + 1 : ℕ) : ℤ) (emb 0 2 M))⟫_ℂ * ζ ^ (m + 1)) g ∧
      ‖g‖ ≤ 2 * a * Real.sqrt R * nrmA O * nrmA M := by
  obtain ⟨x', x'', h1, h2, rfl⟩ := bond_decomp_tl M hM0 hM1
  obtain ⟨g, hg, hb⟩ := (G.pow n).column ha hU hU' R O hO hO1 x' x''
    (by simp [h1]) (by simp [h2]) hζ
  refine ⟨g, ?_, hb⟩
  simpa only [G.inner_pow_colCoef] using hg

end Gate

/-! ### The Abel formula for the anchored current -/

namespace Gate

variable {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] (G : Gate β d)

/-- `⟨J o, T^n J 𝖲^{-1}X⟩ = a_{-1} + ζ a_0 + ζ f(ζ)` with `a_m = ⟨o, T^n 𝖲^m X⟩`,
`f(ζ) = Σ_{m≥1} a_m ζ^m`, for `o ∈ 𝒦_f` and `X` supported on `{0, 1}`. -/
theorem wf_pow_anchor (n : ℕ) (k : ℝ) {o : Hs d} (ho : o ∈ Kf d) {X : Hs d}
    (hX : X ∈ HL (Iv 0 2)) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {g : ℂ}
    (hg : HasSum (fun m : ℕ => ⟪o, (G.Trow ^ n) (Sh ((m + 1 : ℕ) : ℤ) X)⟫_ℂ
      * zk k r ^ (m + 1)) g) :
    ⟪Jz k r o, (G.Trow ^ n) (Jz k r (Sh (-1) X))⟫_ℂ
      = ⟪o, (G.Trow ^ n) (Sh (-1) X)⟫_ℂ
        + zk k r * ⟪o, (G.Trow ^ n) (Sh ((0 : ℕ) : ℤ) X)⟫_ℂ + zk k r * g := by
  have hζ : ‖zk k r‖ < 1 := by rw [norm_zk k h0.le]; exact h1
  have hM : ShComm (G.Trow ^ n) := G.shComm_Trow.pow n
  rw [inner_Jz_abel hM k h0.le h1]
  have hsh : ∀ j : ℤ, Sh j (Sh (-1) X) = Sh (j + -1) X := fun j => by rw [Sh_add]
  have hvan : ∀ j : ℤ, j ≤ -2 → ⟪o, (G.Trow ^ n) (Sh j X)⟫_ℂ = 0 := fun j hj =>
    inner_pow_vanish G (fun w hw => zero_mem_support_of_Kf ho hw) hj
      (by have := Sh_mem_HL hX j; exact HL_mono (fun y hy => by
        simp only [Iv, Set.mem_ofPred_eq] at hy ⊢; omega) this) n
  have e2 : ⟪Rz (zk k r) o, (G.Trow ^ n) (Sh (-1) X)⟫_ℂ = ⟪o, (G.Trow ^ n) (Sh (-1) X)⟫_ℂ := by
    have h := hasSum_inner_Rz_left hζ o ((G.Trow ^ n) (Sh (-1) X))
    have hz' : ∀ m : ℕ, conj (zk k r ^ m) * ⟪Sh (m : ℤ) o, (G.Trow ^ n) (Sh (-1) X)⟫_ℂ
        = if m = 0 then ⟪o, (G.Trow ^ n) (Sh (-1) X)⟫_ℂ else 0 := by
      intro m
      have := inner_Sh (-(m : ℤ)) o ((G.Trow ^ n) (Sh (-1) X))
      rw [neg_neg] at this
      rw [← this, ← hM, hsh]
      split_ifs with hm
      · subst hm; simp
      · rw [hvan _ (by omega), mul_zero]
    simp only [hz'] at h
    exact h.unique (hasSum_ite_eq 0 _)
  have e3 : HasSum (fun m : ℕ => zk k r ^ m * ⟪o, (G.Trow ^ n) (Sh (m : ℤ) (Sh (-1) X))⟫_ℂ)
      (⟪o, (G.Trow ^ n) (Sh (-1) X)⟫_ℂ
        + zk k r * ⟪o, (G.Trow ^ n) (Sh ((0 : ℕ) : ℤ) X)⟫_ℂ + zk k r * g) := by
    rw [← hasSum_nat_add_iff' 2]
    have h2 := hg.mul_left (zk k r)
    convert h2 using 1
    · funext m
      rw [hsh, show ((m + 2 : ℕ) : ℤ) + -1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hsh, zero_add, pow_zero, pow_one,
        one_mul, Nat.cast_zero, Nat.cast_one]
      rw [show (1 : ℤ) + -1 = 0 by norm_num]
      ring
  have e4 := (hasSum_inner_Rz_right hζ (G.Trow ^ n) o (Sh (-1) X)).unique e3
  rw [e2, e4]; ring

/-- The disc estimate applies to the fibre of the power itself, even
when no spatial decay estimate on the row is available. -/
theorem norm_inner_fibre_power_le (k : ℝ) (n : ℕ) {o x : Kf d} {X : Hs d}
    (hX : X ∈ HL (Iv 0 2)) (hx : (x : Hs d) = Fibre.ph k 1 • Sh (-1) X) {C : ℝ}
    (h : ∀ ζ : ℂ, ‖ζ‖ < 1 → ∃ g : ℂ,
      HasSum (fun m : ℕ => ⟪(o : Hs d), (G.Trow ^ n) (Sh ((m + 1 : ℕ) : ℤ) X)⟫_ℂ
        * ζ ^ (m + 1)) g ∧
      ‖⟪(o : Hs d), (G.Trow ^ n) (Sh (-1) X)⟫_ℂ‖
        + ‖⟪(o : Hs d), (G.Trow ^ n) (Sh ((0 : ℕ) : ℤ) X)⟫_ℂ‖ + ‖g‖ ≤ C) :
    ‖⟪o, (fibOp (G.Trow ^ n) k) x⟫_ℂ‖ ≤ C := by
  refine norm_inner_fibOp_le fun r h0 h1 => ?_
  have hζ : ‖zk k r‖ < 1 := by rw [norm_zk k h0.le]; exact h1
  obtain ⟨g, hg, hb⟩ := h (zk k r) hζ
  have hw : wf (G.Trow ^ n) k (o : Hs d) (x : Hs d) r
      = Fibre.ph k 1 * ⟪Jz k r (o : Hs d), (G.Trow ^ n) (Jz k r (Sh (-1) X))⟫_ℂ := by
    unfold wf
    rw [hx, map_smul, map_smul, inner_smul_right]
  rw [hw, norm_mul, Fibre.norm_ph, one_mul, G.wf_pow_anchor n k o.2 hX h0 h1 hg]
  refine le_trans ?_ hb
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hζ.le
  · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hζ.le

/-- **Disc bounds are fibre bounds, at every `k`.** For `x ∈ 𝒦_f` with `x = e^{ik}𝖲^{-1}X`,
`X` supported on `{0, 1}`: if for every `ζ` in the open unit disc
`|a_{-1}| + |a_0| + |Σ_{m≥1} a_m ζ^m| ≤ C` with `a_m = ⟨o, T^n 𝖲^m X⟩`, then
`|⟨o, T(k)^n x⟩| ≤ C`. -/
theorem norm_inner_pow_anchor_le (k : ℝ) (hG : Fibred k G.Trow) (n : ℕ) {o x : Kf d} {X : Hs d}
    (hX : X ∈ HL (Iv 0 2)) (hx : (x : Hs d) = Fibre.ph k 1 • Sh (-1) X) {C : ℝ}
    (h : ∀ ζ : ℂ, ‖ζ‖ < 1 → ∃ g : ℂ,
      HasSum (fun m : ℕ => ⟪(o : Hs d), (G.Trow ^ n) (Sh ((m + 1 : ℕ) : ℤ) X)⟫_ℂ
        * ζ ^ (m + 1)) g ∧
      ‖⟪(o : Hs d), (G.Trow ^ n) (Sh (-1) X)⟫_ℂ‖
        + ‖⟪(o : Hs d), (G.Trow ^ n) (Sh ((0 : ℕ) : ℤ) X)⟫_ℂ‖ + ‖g‖ ≤ C) :
    ‖⟪o, (G.Tf k ^ n) x⟫_ℂ‖ ≤ C := by
  unfold Tf
  rw [← fibOp_pow hG n]
  exact G.norm_inner_fibre_power_le k n hX hx h

end Gate

end Kpz.Rows
