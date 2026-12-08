import Kpz.LaxFamily.OneRow
import Kpz.LaxFamily.Reality

/-!
# cor:mixed for every Lax family: the field `localize_mixed`

For a two-eigenvalue Lax family `F` with nonzero charge `y` (def:lax-family), cor:mixed with the
changes listed in the proof of thm:lax-family:

* `isStd_Pi_two_bondOp`: a bond operator `Σ_t x'_t ⊗ x''_t` with traceless letters on two sites of
  `I` lies in `Ran P_2` (for every frame with the standard matrix units);
* `lax_near_block`: the coefficients `a_m = ⟨O, T^n 𝖲^m 𝗑⟩`, `m ∈ {-1, 0}`, for `O` on
  `[-R₀+1, 0]`, are bounded by `‖O‖ √ι (ρ^n + 8/(1-ρ) √r μ^J)` under the hypotheses of prop:block
  for the `r = R₀ + 1 + m` sites of the window (`block_lax`, the currents lie in `𝒜_I ∩ Ran P_2`);
* `lax_mixed_fib`: **cor:mixed in fibre form**, at every `k`: for `o ∈ 𝒦_f` on `[-R, 0]` without
  one-site part, `|⟨o, T_s(k)^n x_k⟩| ≤ ‖o‖ √ι (2ρ^n + 16/(1-ρ) √(R+2) μ^J + 2√R a)`, where `a`
  bounds the fresh maps of the stacked gate (lem:column, `Gate.column_pow`);
* `block_consts`: the constants of prop:block for a Lax family, `C_⋆` and `ε₀`, from
  `W_s ≥ w s²` ((R8)), the coherent error `δ_s = C_coh/√s` ((R4)) and `C_deg` ((R5)): if
  `λ = C_⋆(J+1)^{3/2}√(R₀+1)/s ≤ ε₀` and `(J+1)/√(s+1) ≤ ε₀`, the hypotheses of prop:block hold
  with `μ = √λ` and `ρ = (1+|c_adj|)/2` for every `r ≤ R₀ + 1`;
* `lax_mixed`: cor:mixed with these constants.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Matrix Finset
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.LaxFamily

open Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound

/-! ### Bond operators lie in `Ran P_2` -/

section PiTwo

variable {α : Type} [Fintype α] [DecidableEq α] {d r : ℕ} [NeZero d]
  {F : Frame (α × Cfg d r) d r α}

lemma isStd_Uptr_siteHom (hF : F.IsStd) (j : Fin r) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (F.U j).ptr (siteHom α (Cfg d r) Y) = siteHom α (Cfg d r) ((siteMU j).ptr Y) := by
  unfold MU.ptr
  simp only [hF.U_E, siteMU_E, map_smul, map_sum, map_mul]

lemma ptr_bondOp_left {y y' : Fin r} (hyy : y ≠ y') {T : Type*} [Fintype T]
    (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) (h' : ∀ t, trace (x' t) = 0) :
    (siteMU y).ptr (bondOp y y' x' x'') = 0 := by
  unfold bondOp
  rw [MU.ptr_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [ptr_loc_loc_left hyy, h', mul_zero, zero_smul]

lemma ptr_bondOp_right {y y' : Fin r} (hyy : y ≠ y') {T : Type*} [Fintype T]
    (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) (h'' : ∀ t, trace (x'' t) = 0) :
    (siteMU y').ptr (bondOp y y' x' x'') = 0 := by
  unfold bondOp
  rw [MU.ptr_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [ptr_loc_loc_right hyy, h'', mul_zero, zero_smul]

lemma comm_bondOp {j y y' : Fin r} (hy : j ≠ y) (hy' : j ≠ y') {T : Type*} [Fintype T]
    (x' x'' : T → Matrix (Fin d) (Fin d) ℂ) : (siteMU j).Comm (bondOp y y' x' x'') :=
  MU.comm_sum _ _ fun _ _ =>
    MU.comm_mul _ (comm_loc_of_ne (Ne.symm hy) _) (comm_loc_of_ne (Ne.symm hy') _)

/-- A bond operator with traceless letters on two sites lies in `Ran P_{{y,y'}} ⊂ Ran P_2`
(lem:charge-current(iii)), for every frame with the standard matrix units. -/
theorem isStd_Pi_two_bondOp [Nonempty α] (hF : F.IsStd) {y y' : Fin r} (hyy : y ≠ y')
    {T : Type*} [Fintype T] (x' x'' : T → Matrix (Fin d) (Fin d) ℂ)
    (h' : ∀ t, trace (x' t) = 0) (h'' : ∀ t, trace (x'' t) = 0) :
    F.Pi 2 (siteHom α (Cfg d r) (bondOp y y' x' x'')) = siteHom α (Cfg d r) (bondOp y y' x' x'') := by
  set X := siteHom α (Cfg d r) (bondOp y y' x' x'') with hX
  have hpi : ∀ k, F.pi {y, y'} k X = X := by
    intro k
    rw [Frame.pi_apply, hX, isStd_Uptr_siteHom hF]
    by_cases hk : k ∈ ({y, y'} : Finset (Fin r))
    · rw [if_pos hk]
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · rw [ptr_bondOp_left hyy x' x'' h', map_zero, sub_zero]
      · rw [Finset.mem_singleton.mp hk', ptr_bondOp_right hyy x' x'' h'', map_zero, sub_zero]
    · rw [if_neg hk]
      have hky : k ≠ y := fun h => hk (h ▸ Finset.mem_insert_self _ _)
      have hky' : k ≠ y' := fun h => hk (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [(siteMU k).ptr_of_comm (comm_bondOp hky hky' x' x'')]
  have hPS : F.PS {y, y'} X = X := by
    have hl : ∀ l : List (Fin r), F.PSl {y, y'} l X = X := by
      intro l
      induction l with
      | nil => rfl
      | cons k l ih => rw [Frame.PSl_cons, ih, hpi]
    exact hl (lI r)
  have hT : ({y, y'} : Finset (Fin r)) ∈ univ.filter (fun S : Finset (Fin r) => S.card = 2) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.card_pair hyy⟩
  have e : ∀ S : Finset (Fin r), F.PS S X = if S = {y, y'} then X else 0 := by
    intro S
    conv_lhs => rw [← hPS]
    rw [F.PS_PS]
    split_ifs with h
    · rw [h, hPS]
    · rfl
  unfold Frame.Pi Frame.PSset
  rw [Finset.sum_congr rfl (fun S _ => e S), Finset.sum_ite_eq', if_pos hT]

end PiTwo

/-! ### The near coefficients under prop:block -/

section Near

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
  [NeZero n]

lemma pos_N_of_ne {y : Fin N → ℝ} (hy : y ≠ 0) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; exact absurd (funext fun i => i.elim0) hy
  · exact h

/-- The current `𝖲^m 𝗑` on the window `[-R₀+1, k]` (`m = k - 1`) is a bond operator with
traceless letters on the sites `R₀ + k - 2`, `R₀ + k - 1`. -/
lemma toMat_Sh_xv_bondOp (y : Fin N → ℝ) (hy : y ≠ 0) {R₀ k : ℕ} (hR : 2 ≤ R₀) :
    ∃ x' x'' : (Fin 2 → Lt n) → Matrix (Fin n) (Fin n) ℂ,
      (∀ t, trace (x' t) = 0) ∧ (∀ t, trace (x'' t) = 0) ∧
      toMat (-(R₀ : ℤ) + 1) (R₀ + k) (Sh ((k : ℤ) - 1) ((bondOf S).xv (S.V.act y)))
        = bondOp (⟨R₀ + k - 2, by omega⟩ : Fin (R₀ + k)) ⟨R₀ + k - 2 + 1, by omega⟩ x' x'' := by
  have hc := bondOf_conserves S y hy
  obtain ⟨x', x'', h', h'', hj⟩ := bond_decomp_tl ((bondOf S).jcur2 (S.V.act y))
    (Bond.ptr_jcur2_left hc) Bond.ptr_jcur2_right
  refine ⟨fun t => (((Real.sqrt (chi (S.V.act y)) : ℝ) : ℂ))⁻¹ • x' t, x'',
    fun t => by rw [trace_smul, h', smul_zero], h'', ?_⟩
  rw [toMat_Sh_bond_xv (bondOf S) (L := R₀ + k) (o := R₀ + k - 2) _ _ (by omega), hj,
    padL_bondOp (by omega)]
  unfold bondOp
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [loc_smul, smul_mul_assoc]

/-- **The near coefficients under prop:block** (proof of cor:mixed for a Lax family): for `O`
on `[-R₀+1, 0]` and `m = k - 1 ∈ {-1, 0}`, under the hypotheses of prop:block (`block_lax`) for
the `r = R₀ + k` sites of `[-R₀+1, k]`,
`|⟨O, T^n 𝖲^m 𝗑⟩| ≤ ‖O‖ √ι (ρ^n + 8/(1-ρ) √r μ^J)`. -/
theorem lax_near_block (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0)
    {s : ℕ} (hs : 1 ≤ s) {θ : Fin N → ℝ} {δ : ℝ} (hcoh : IsCoh S (laxGate F hF.r1 s hs 0) θ δ)
    {Cdeg : ℝ} (Fl : LaxData.Filtration (F.aux s) Cdeg) (J : ℕ) (hJ : 2 ≤ J) {μ ρ : ℝ}
    (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) {R₀ k : ℕ} (hR : 2 ≤ R₀)
    (hκJ : F.κX * Real.sqrt (S.V.cT * Cdeg) * (((4 * (J + 1) + 2 : ℕ) : ℝ) + 1)
      / Real.sqrt (F.W s) * Real.sqrt (((J + 1 : ℕ) : ℝ) * ((R₀ + k : ℕ) : ℝ)) ≤ μ ^ 2)
    (hρ : |cadj S θ| + (((R₀ + k : ℕ) : ℝ) * (F.κX ^ 2 * S.V.cT / (2 * F.W s)
      * (Cdeg * (((2 * J : ℕ) : ℝ) + 1) ^ 2)) + 2 * (J * δ) + 8 * μ) ≤ ρ) (hρ1 : ρ < 1)
    {O : Hs n} (hO : O ∈ HL (Iv (-(R₀ : ℤ) + 1) R₀)) (t : ℕ) :
    haveI := nonempty_aux F hF.r4 hs
    ‖⟪O, ((laxGate F hF.r1 s hs 0).Trow ^ t)
        (Sh ((k : ℤ) - 1) ((bondOf S).xv (S.V.act y)))⟫_ℂ‖
      ≤ ‖O‖ * (Real.sqrt ((bondOf S).iota (S.V.act y))
        * (ρ ^ t + 8 / (1 - ρ) * Real.sqrt ((R₀ + k : ℕ) : ℝ) * μ ^ J)) := by
  have := nonempty_aux F hF.r4 hs
  have hN := pos_N_of_ne hy
  set G := laxGate F hF.r1 s hs 0 with hGdef
  set η := bondOf S with hηdef
  set q := S.V.act y with hqdef
  have hqH : qᴴ = q := S.V.act_herm y
  have hq0 : q ≠ 0 := S.V.act_ne_zero S.cV_pos y hy
  have hι : 0 ≤ η.iota q := by rw [← Bond.norm_xv_sq hqH hq0]; positivity
  have hx : Sh ((k : ℤ) - 1) (η.xv q) ∈ HL (Iv ((k : ℤ) - 1) 2) := by
    have := Sh_mem_HL (Bond.xv_mem (η := η) (q := q)) ((k : ℤ) - 1)
    rwa [zero_add] at this
  rw [inner_pow_local G hR hO hx t]
  refine (pair_le _ _).trans ?_
  set Y := toMat (-(R₀ : ℤ) + 1) (R₀ + k) (Sh ((k : ℤ) - 1) (η.xv q)) with hYdef
  have hY := toMat_Sh_bond_xv η (q := q) (L := R₀ + k) (o := R₀ + k - 2) (-(R₀ : ℤ) + 1)
    ((k : ℤ) - 1) (by omega)
  have hYm : Y ∈ adjC S (R₀ + k) := by
    rw [hYdef, hY]; exact Submodule.smul_mem _ _ (cur_mem_adjC S (by omega) _ y)
  have hG : G.R = Rof (F.aux s) F.κX (F.c s) (F.W s) 0 := rfl
  have hGc : ∀ γ, Commute ((F.aux s).grp γ ⊗ₖ S.V.grp γ) G.R :=
    fun γ => Rof_comm_grp (F.aux s) _ _ _ 0 γ
  have hPi : (laxFrame G hG hF.κX_pos.le (hF.r1 s hs).1 (hF.r1 s hs).2 Fl (R₀ + k)).Pi 2
      (siteHom (ι s) (Cfg n (R₀ + k)) Y) = siteHom (ι s) (Cfg n (R₀ + k)) Y := by
    obtain ⟨x', x'', h', h'', hb⟩ := toMat_Sh_xv_bondOp (S := S) y hy (k := k) hR
    rw [hYdef, hb]
    exact isStd_Pi_two_bondOp (laxFrame_isStd G hG hF.κX_pos.le (hF.r1 s hs).1 (hF.r1 s hs).2 Fl)
      (by simp [Fin.ext_iff]) x' x'' h' h''
  have hb := block_lax G hG hF.κX_pos.le (hF.r1 s hs).1 (hF.r1 s hs).2 Fl hGc hcoh hN J hJ hμ0 hμ
    hκJ hρ hρ1 (siteHom_mem_adjA hYm) hPi t
  have hit : ∀ m : ℕ, ((laxFrame G hG hF.κX_pos.le (hF.r1 s hs).1 (hF.r1 s hs).2 Fl
      (R₀ + k)).chan univ)^[m] (siteHom (ι s) (Cfg n (R₀ + k)) Y)
      = siteHom (ι s) (Cfg n (R₀ + k)) ((G.TcU)^[m] Y) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact laxFrame_chan_univ G hG hF.κX_pos.le (hF.r1 s hs).1 (hF.r1 s hs).2 Fl _
  rw [hit, hn_siteHom, hn_siteHom] at hb
  have hcard : 0 < Real.sqrt (Fintype.card (ι s)) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  set B := ρ ^ t + 8 / (1 - ρ) * Real.sqrt ((R₀ + k : ℕ) : ℝ) * μ ^ J with hB
  have hb' : hn ((G.TcU)^[t] Y) ≤ B * hn Y := by
    have h2 : Real.sqrt (Fintype.card (ι s)) * hn ((G.TcU)^[t] Y)
        ≤ Real.sqrt (Fintype.card (ι s)) * (B * hn Y) := by
      refine hb.trans (le_of_eq ?_); rw [hB]; ring
    exact le_of_mul_le_mul_left h2 hcard
  have hnr : ∀ (v : Hs n) (hv : v ∈ HL (Iv (-(R₀ : ℤ) + 1) (R₀ + k))),
      nrmA (toMat (-(R₀ : ℤ) + 1) (R₀ + k) v) = ‖v‖ := fun v hv => by
    rw [← norm_emb (-(R₀ : ℤ) + 1), emb_eq_of_mem hv]
  have hO' : O ∈ HL (Iv (-(R₀ : ℤ) + 1) (R₀ + k)) :=
    HL_mono (fun z hz => by simp only [Iv, Set.mem_ofPred_eq] at hz ⊢; omega) hO
  have hx' : Sh ((k : ℤ) - 1) (η.xv q) ∈ HL (Iv (-(R₀ : ℤ) + 1) (R₀ + k)) :=
    HL_mono (fun z hz => by simp only [Iv, Set.mem_ofPred_eq] at hz ⊢; push_cast at hz ⊢; omega) hx
  rw [hnr _ hO']
  have hd : 0 < Real.sqrt ((n : ℝ) ^ (R₀ + k)) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    positivity)
  have hYn : hn Y = Real.sqrt (η.iota q) * Real.sqrt ((n : ℝ) ^ (R₀ + k)) := by
    have := hnr _ hx'
    rw [nrmA_eq, norm_Sh_bond_xv η hqH hq0, div_eq_iff hd.ne'] at this
    exact this
  have h2 : nrmA ((G.TcU)^[t] Y) ≤ Real.sqrt (η.iota q) * B := by
    rw [nrmA_eq, div_le_iff₀ hd]
    refine hb'.trans (le_of_eq ?_)
    rw [hYn]; ring
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- **cor:mixed for a Lax family, in fibre form**, at every `k`: for `o ∈ 𝒦_f` on `[-R, 0]`
without one-site part, under the hypotheses of prop:block for `r = R + 2` and with `a` bounding the
fresh maps of the stacked gate `R_s(0)^{(t)}` (lem:fresh),
`|⟨o, T_s(k)^t x_k⟩| ≤ ‖o‖ √ι (2ρ^t + 16/(1-ρ) √(R+2) μ^J + 2√R a)`. -/
theorem lax_mixed_fib (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0)
    {s : ℕ} (hs : 1 ≤ s) {θ : Fin N → ℝ} {δ : ℝ} (hcoh : IsCoh S (laxGate F hF.r1 s hs 0) θ δ)
    {Cdeg : ℝ} (Fl : LaxData.Filtration (F.aux s) Cdeg) (J : ℕ) (hJ : 2 ≤ J) {μ ρ : ℝ}
    (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) {R : ℕ} (hR : 1 ≤ R)
    (hκJ : F.κX * Real.sqrt (S.V.cT * Cdeg) * (((4 * (J + 1) + 2 : ℕ) : ℝ) + 1)
      / Real.sqrt (F.W s) * Real.sqrt (((J + 1 : ℕ) : ℝ) * ((R + 2 : ℕ) : ℝ)) ≤ μ ^ 2)
    (hρ : |cadj S θ| + (((R + 2 : ℕ) : ℝ) * (F.κX ^ 2 * S.V.cT / (2 * F.W s)
      * (Cdeg * (((2 * J : ℕ) : ℝ) + 1) ^ 2)) + 2 * (J * δ) + 8 * μ) ≤ ρ) (hρ1 : ρ < 1)
    (t : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hU : haveI := nonempty_aux F hF.r4 hs; FreshC ((laxGate F hF.r1 s hs 0).pow t).R a)
    (hU' : haveI := nonempty_aux F hF.r4 hs; FreshC ((laxGate F hF.r1 s hs 0).pow t).Rᴴ a)
    {o : Fibre.Kf n} (ho : (o : Hs n) ∈ HL (Iv (-(R : ℤ)) (R + 1)))
    (h1 : NoOneSite 0 (o : Hs n)) (k : ℝ) :
    ‖⟪o, (laxRow F hF 0 k s ^ t) ((bondOf S).xk (S.V.act y) k)⟫_ℂ‖
      ≤ ‖o‖ * (Real.sqrt ((bondOf S).iota (S.V.act y))
        * (2 * ρ ^ t + 2 * (8 / (1 - ρ)) * Real.sqrt ((R + 2 : ℕ) : ℝ) * μ ^ J
          + 2 * Real.sqrt R * a)) := by
  have := nonempty_aux F hF.r4 hs
  set G := laxGate F hF.r1 s hs 0 with hGdef
  set η := bondOf S with hηdef
  set q := S.V.act y with hqdef
  have hqH : qᴴ = q := S.V.act_herm y
  have hq0 : q ≠ 0 := S.V.act_ne_zero S.cV_pos y hy
  have hc : η.Conserves q := bondOf_conserves S y hy
  have hι : 0 ≤ η.iota q := by rw [← Bond.norm_xv_sq hqH hq0]; positivity
  have hfib : Fibre.Fibred k G.Trow := by
    obtain ⟨hfibs, -, -⟩ := lax_rows F hF.r1 hF.r4 hF.r5 hs
    have e1 : ((laxFam F hF.r1 hF.r4).G s).Trow = G.Trow :=
      laxFam_transport (fun _ _ _ _ G => G.Trow) F hF.r1 hF.r4 hs
    rw [← e1]; exact (hfibs k).1
  set X := η.xv q with hXdef
  have hX : X ∈ HL (Iv 0 2) := Bond.xv_mem
  rw [laxRow_of F hF 0 k hs]
  refine G.norm_inner_pow_anchor_le k hfib t hX (bond_coe_xk η hc k) fun ζ hζ => ?_
  have hemb := emb_eq_of_mem ho
  have hnrm : nrmA (toMat (-(R : ℤ)) (R + 1) (o : Hs n)) = ‖o‖ := by
    rw [← norm_emb (-(R : ℤ)), hemb]; rfl
  have hMe : emb 0 2 ((((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jcur2 q) = X := by
    rw [emb_smul]; rfl
  have hM0 : (siteMU (0 : Fin 2)).ptr ((((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jcur2 q) = 0 := by
    rw [(siteMU (0 : Fin 2)).ptr_smul, Bond.ptr_jcur2_left hc, smul_zero]
  have hM1 : (siteMU (1 : Fin 2)).ptr ((((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jcur2 q) = 0 := by
    rw [(siteMU (1 : Fin 2)).ptr_smul, Bond.ptr_jcur2_right, smul_zero]
  have hnM : nrmA ((((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ • η.jcur2 q) = Real.sqrt (η.iota q) := by
    rw [← norm_emb (0 : ℤ), hMe, ← Bond.norm_xv_sq hqH hq0, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨g, hg, hgb⟩ := G.column_pow t R ha hU hU' (toMat (-(R : ℤ)) (R + 1) (o : Hs n))
    (ptr_last_toMat o.2) (ptrLeft_toMat o.2 h1) _ hM0 hM1 hζ
  rw [hemb, hMe] at hg
  rw [hnrm, hnM] at hgb
  refine ⟨g, hg, ?_⟩
  have hO2 : (o : Hs n) ∈ HL (Iv (-((R + 2 : ℕ) : ℤ) + 1) (R + 2)) :=
    HL_mono (fun z hz => by simp only [Iv, Set.mem_ofPred_eq] at hz ⊢; push_cast at hz ⊢; omega) ho
  have hO1 : (o : Hs n) ∈ HL (Iv (-((R + 1 : ℕ) : ℤ) + 1) (R + 1)) :=
    HL_mono (fun z hz => by simp only [Iv, Set.mem_ofPred_eq] at hz ⊢; push_cast at hz ⊢; omega) ho
  have e1 := lax_near_block F hF hy hs hcoh Fl J hJ hμ0 hμ (R₀ := R + 2) (k := 0) (by omega)
    hκJ hρ hρ1 hO2 t
  have e2 := lax_near_block F hF hy hs hcoh Fl J hJ hμ0 hμ (R₀ := R + 1) (k := 1) (by omega)
    hκJ hρ hρ1 hO1 t
  rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num] at e1
  rw [show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by norm_num] at e2
  have hon : ‖(o : Hs n)‖ = ‖o‖ := rfl
  rw [hon] at e1 e2
  have hsq : 0 ≤ Real.sqrt (η.iota q) := Real.sqrt_nonneg _
  have ho0 : 0 ≤ ‖o‖ := norm_nonneg _
  calc _ ≤ ‖o‖ * (Real.sqrt (η.iota q) * (ρ ^ t + 8 / (1 - ρ) * Real.sqrt ((R + 2 + 0 : ℕ) : ℝ)
          * μ ^ J)) + ‖o‖ * (Real.sqrt (η.iota q) * (ρ ^ t + 8 / (1 - ρ)
          * Real.sqrt ((R + 1 + 1 : ℕ) : ℝ) * μ ^ J))
        + 2 * a * Real.sqrt R * ‖o‖ * Real.sqrt (η.iota q) := add_le_add (add_le_add e1 e2) hgb
    _ = _ := by
        have e3 : ((R + 1 + 1 : ℕ) : ℝ) = ((R + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [e3]
        ring

end Near

/-! ### The constants of prop:block for a Lax family -/

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- **The constants of prop:block for a Lax family** (proof of thm:lax-family). Let
`κ(D) = a(D+3)/√W_s` with `W_s ≥ w s²` ((R8)), the identity-to-identity cost `r e C_deg (2J+1)²/(2W_s)`
and the coherent error `δ_s = |C|/√s` ((R4)). There are `C_⋆, ε₀ > 0` such that if
`λ = C_⋆(J+1)^{3/2}√(R₀+1)/s ≤ ε₀` and `(J+1)/√(s+1) ≤ ε₀`, then `μ = √λ` satisfies the hypotheses
of prop:block (`block_lax`) with `ρ = (1+c)/2`, `c = |c_adj|`, for every `r ≤ R₀ + 1`. -/
theorem block_consts {c a e Cd C w : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hw : 0 < w) :
    ∃ Cstar eps0 : ℝ, 0 < Cstar ∧ 0 < eps0 ∧ ∀ (Ws l : ℝ) (s J r R₀ : ℕ), 1 ≤ s →
      w * (s : ℝ) ^ 2 ≤ Ws → r ≤ R₀ + 1 →
      l = Cstar * ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt ((R₀ : ℝ) + 1) / s → l ≤ eps0 →
      ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ eps0 →
      0 < Real.sqrt l ∧ Real.sqrt l ≤ 1 / 2 ∧
      a * (((4 * (J + 1) + 2 : ℕ) : ℝ) + 1) / Real.sqrt Ws * Real.sqrt (((J + 1 : ℕ) : ℝ) * r)
        ≤ Real.sqrt l ^ 2 ∧
      c + ((r : ℝ) * (e / (2 * Ws) * (Cd * (((2 * J : ℕ) : ℝ) + 1) ^ 2)))
        + 2 * (J * (|C| / Real.sqrt s)) + 8 * Real.sqrt l ≤ (1 + c) / 2 := by
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  set Cs := 7 * a / Real.sqrt w + 1 with hCs
  have hCs0 : 0 < Cs := by positivity
  set M := 2 * e * |Cd| / (w * Cs ^ 2) + 3 * |C| + 8 with hM
  have hT0 : 0 ≤ 2 * e * |Cd| / (w * Cs ^ 2) := by positivity
  have hM8 : 8 ≤ M := by have := abs_nonneg C; linarith
  have hM0 : 0 < M := by linarith
  have h1c : 0 < 1 - c := by linarith
  refine ⟨Cs, ((1 - c) / (2 * M)) ^ 2, hCs0, by positivity, ?_⟩
  intro Ws l s J r R₀ hs hWs hr hl hlε hJε
  set ε := ((1 - c) / (2 * M)) ^ 2 with hεdef
  have hsqε : Real.sqrt ε = (1 - c) / (2 * M) := Real.sqrt_sq (by positivity)
  have hsε1 : Real.sqrt ε ≤ 1 / 16 := by
    rw [hsqε, div_le_iff₀ (by positivity)]; nlinarith
  have hsε0 : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
  have hεsq : ε ≤ Real.sqrt ε := by
    have h := Real.mul_self_sqrt (show 0 ≤ ε by positivity)
    nlinarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hJ0 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hR0 : 0 < Real.sqrt ((R₀ : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hJ32 := rpow_three_halves hJ0.le
  have hl0 : 0 < l := by rw [hl]; positivity
  have hle1 : l ≤ 1 := by linarith
  have hμ : Real.sqrt l ≤ Real.sqrt ε := Real.sqrt_le_sqrt hlε
  have hW0 : 0 < Ws := lt_of_lt_of_le (by positivity) hWs
  have hrR : (r : ℝ) ≤ (R₀ : ℝ) + 1 := by exact_mod_cast hr
  refine ⟨Real.sqrt_pos.2 hl0, by linarith, ?_, ?_⟩
  · rw [Real.sq_sqrt hl0.le]
    have hsqW : Real.sqrt w * s ≤ Real.sqrt Ws := by
      rw [← Real.sqrt_sq hs0.le, ← Real.sqrt_mul hw.le]; exact Real.sqrt_le_sqrt hWs
    have h47 : (((4 * (J + 1) + 2 : ℕ) : ℝ) + 1) ≤ 7 * ((J : ℝ) + 1) := by
      push_cast; linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
    have hJr : Real.sqrt (((J + 1 : ℕ) : ℝ) * r)
        ≤ Real.sqrt ((J : ℝ) + 1) * Real.sqrt ((R₀ : ℝ) + 1) := by
      rw [← Real.sqrt_mul hJ0.le]
      exact Real.sqrt_le_sqrt (by push_cast; exact mul_le_mul_of_nonneg_left hrR hJ0.le)
    have hpos : 0 < Real.sqrt w * s := by positivity
    have hsW : 0 < Real.sqrt Ws := Real.sqrt_pos.2 hW0
    calc a * (((4 * (J + 1) + 2 : ℕ) : ℝ) + 1) / Real.sqrt Ws * Real.sqrt (((J + 1 : ℕ) : ℝ) * r)
        ≤ a * (7 * ((J : ℝ) + 1)) / (Real.sqrt w * s)
            * (Real.sqrt ((J : ℝ) + 1) * Real.sqrt ((R₀ : ℝ) + 1)) := by
          gcongr
      _ = 7 * a / Real.sqrt w * (((J : ℝ) + 1) * Real.sqrt ((J : ℝ) + 1))
            * Real.sqrt ((R₀ : ℝ) + 1) / s := by
          field_simp
      _ ≤ Cs * (((J : ℝ) + 1) * Real.sqrt ((J : ℝ) + 1)) * Real.sqrt ((R₀ : ℝ) + 1) / s := by
          gcongr; rw [hCs]; linarith
      _ = l := by rw [hl, hJ32]
  · have hsqs : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.2 hs0
    have hl2 : l ^ 2 = Cs ^ 2 * (((J : ℝ) + 1) ^ 3 * ((R₀ : ℝ) + 1)) / (s : ℝ) ^ 2 := by
      rw [hl, hJ32, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hJ0.le,
        Real.sq_sqrt (by positivity)]
      ring
    have hT1 : (r : ℝ) * (e / (2 * Ws) * (Cd * (((2 * J : ℕ) : ℝ) + 1) ^ 2))
        ≤ 2 * e * |Cd| / (w * Cs ^ 2) * Real.sqrt ε := by
      have h2J : (((2 * J : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((J : ℝ) + 1) ^ 3 := by
        have hJn : (0 : ℝ) ≤ J := Nat.cast_nonneg J
        have h1 : (((2 * J : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((J : ℝ) + 1) ^ 2 := by
          push_cast; nlinarith
        have h2 : ((J : ℝ) + 1) ^ 2 ≤ ((J : ℝ) + 1) ^ 3 :=
          pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have hCd : Cd * (((2 * J : ℕ) : ℝ) + 1) ^ 2 ≤ |Cd| * (4 * ((J : ℝ) + 1) ^ 3) :=
        (mul_le_mul_of_nonneg_right (le_abs_self Cd) (by positivity)).trans
          (mul_le_mul_of_nonneg_left h2J (abs_nonneg _))
      have he' : e / (2 * Ws) ≤ e / (2 * (w * s ^ 2)) :=
        div_le_div_of_nonneg_left he (by positivity) (by linarith)
      have hA : (r : ℝ) * (e / (2 * Ws) * (Cd * (((2 * J : ℕ) : ℝ) + 1) ^ 2))
          ≤ ((R₀ : ℝ) + 1) * (e / (2 * (w * s ^ 2)) * (|Cd| * (4 * ((J : ℝ) + 1) ^ 3))) := by
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        calc (r : ℝ) * (e / (2 * Ws) * (Cd * (((2 * J : ℕ) : ℝ) + 1) ^ 2))
            ≤ (r : ℝ) * (e / (2 * Ws) * (|Cd| * (4 * ((J : ℝ) + 1) ^ 3))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCd (by positivity)) hr0
          _ ≤ ((R₀ : ℝ) + 1) * (e / (2 * (w * s ^ 2)) * (|Cd| * (4 * ((J : ℝ) + 1) ^ 3))) :=
              mul_le_mul hrR (mul_le_mul_of_nonneg_right he' (by positivity)) (by positivity)
                (by positivity)
      have hB : ((R₀ : ℝ) + 1) * (e / (2 * (w * s ^ 2)) * (|Cd| * (4 * ((J : ℝ) + 1) ^ 3)))
          = 2 * e * |Cd| / (w * Cs ^ 2) * l ^ 2 := by
        rw [hl2]; field_simp; ring
      have hl2le : l ^ 2 ≤ Real.sqrt ε := by
        have : l ^ 2 ≤ l := by rw [sq]; exact mul_le_of_le_one_right hl0.le hle1
        linarith
      calc _ ≤ _ := hA
        _ = _ := hB
        _ ≤ _ := mul_le_mul_of_nonneg_left hl2le hT0
    have hT2 : 2 * ((J : ℝ) * (|C| / Real.sqrt s)) ≤ 3 * |C| * Real.sqrt ε := by
      have hss : Real.sqrt ((s : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt s := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
      have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [show (3 : ℝ) / 2 = Real.sqrt ((3 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsp : 0 < Real.sqrt ((s : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      have hJs : ((J : ℝ) + 1) / Real.sqrt s ≤ 3 / 2 * ε := by
        rw [div_le_iff₀ hsqs]
        have h1 := (div_le_iff₀ hsp).1 hJε
        have hε0 : 0 ≤ ε := by positivity
        have h2 : ε * Real.sqrt ((s : ℝ) + 1) ≤ ε * (Real.sqrt 2 * Real.sqrt s) :=
          mul_le_mul_of_nonneg_left hss hε0
        have h3 : ε * (Real.sqrt 2 * Real.sqrt s) ≤ ε * (3 / 2 * Real.sqrt s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs2 hsqs.le) hε0
        linarith
      have hJ' : (J : ℝ) / Real.sqrt s ≤ ((J : ℝ) + 1) / Real.sqrt s :=
        div_le_div_of_nonneg_right (by linarith) hsqs.le
      have e1 : 2 * ((J : ℝ) * (|C| / Real.sqrt s)) = 2 * |C| * ((J : ℝ) / Real.sqrt s) := by ring
      rw [e1]
      calc 2 * |C| * ((J : ℝ) / Real.sqrt s) ≤ 2 * |C| * (3 / 2 * ε) :=
            mul_le_mul_of_nonneg_left (hJ'.trans hJs) (by positivity)
        _ = 3 * |C| * ε := by ring
        _ ≤ 3 * |C| * Real.sqrt ε := mul_le_mul_of_nonneg_left hεsq (by positivity)
    have hMε : M * Real.sqrt ε = (1 - c) / 2 := by rw [hsqε]; field_simp
    have e2 : 2 * e * |Cd| / (w * Cs ^ 2) * Real.sqrt ε + 3 * |C| * Real.sqrt ε + 8 * Real.sqrt ε
        = M * Real.sqrt ε := by rw [hM]; ring
    linarith

/-! ### cor:mixed for a Lax family -/

section Mixed

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
  [NeZero n]

/-- `W_s ≥ σ²s²/2` for `s ≥ 2|C|/σ²` ((R8)). -/
lemma W_ge_of_growth {W : ℝ} {σ C : ℝ} (hσ : 0 < σ) {s : ℕ}
    (h : |W - σ ^ 2 * (s : ℝ) ^ 2| ≤ C * s) (hs : 2 * |C| / σ ^ 2 ≤ (s : ℝ)) :
    σ ^ 2 / 2 * (s : ℝ) ^ 2 ≤ W := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h2 : 2 * |C| ≤ σ ^ 2 * s := by rw [div_le_iff₀ hσ2] at hs; linarith
  have h3 : C * s ≤ |C| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs0
  have h4 := (abs_le.1 h).1
  have h5 := mul_le_mul_of_nonneg_right h2 hs0
  nlinarith

/-- **cor:mixed for every Lax family** (proof of thm:lax-family), in the fibre at every `k`: there
are `ρ < 1`, `C_fr`, `C_⋆`, `ε₀`, `C_blk` and `s₁` such that for `A ≥ 2√ι`, `p_s ∈ [min(1, C_fr/s²), 1]`,
`s ≥ s₁`, `J ≥ 2`, `R₀ ≥ 2`, `λ = C_⋆(J+1)^{3/2}√(R₀+1)/s ≤ ε₀` and `(J+1)/√(s+1) ≤ ε₀`, every
`o ∈ 𝒦_f` supported in `[-R₀+1, 0]` without one-site part at `0` has
`|⟨o, T_s(k)^t x_k⟩| ≤ ‖o‖ (A ρ^t + C_blk √(R₀+1) λ^{J/2} + A √R₀ (1-(1-p_s)^t))`
(prop:block with `block_consts`, lem:column with lem:fresh). -/
theorem lax_mixed (F : LaxData S ι) {y : Fin N → ℝ} (hF : IsLaxFamily y F) (hy : y ≠ 0) :
    ∃ ρ Cfr Cstar eps0 Cblk : ℝ, ∃ s1 : ℕ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ Cfr ∧ 0 < Cstar ∧ 0 < eps0 ∧
      0 ≤ Cblk ∧ 1 ≤ s1 ∧
      ∀ (A : ℝ) (p : ℕ → ℝ), 2 * Real.sqrt ((bondOf S).iota (S.V.act y)) ≤ A →
      ∀ (s J t R₀ : ℕ) (k : ℝ), s1 ≤ s → 2 ≤ J → 2 ≤ R₀ →
        Cstar * ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt ((R₀ : ℝ) + 1) / s ≤ eps0 →
        ((J : ℝ) + 1) / Real.sqrt ((s : ℝ) + 1) ≤ eps0 →
        min 1 (Cfr / (s : ℝ) ^ 2) ≤ p s → p s ≤ 1 →
        ∀ o : Fibre.Kf n, (o : Hs n) ∈ HL (Iv (-(R₀ : ℤ) + 1) R₀) → NoOneSite 0 (o : Hs n) →
        ‖⟪o, (laxRow F hF 0 k s ^ t) ((bondOf S).xk (S.V.act y) k)⟫_ℂ‖
          ≤ ‖o‖ * (A * ρ ^ t + Cblk * Real.sqrt ((R₀ : ℝ) + 1)
              * (Cstar * ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt ((R₀ : ℝ) + 1) / s)
                ^ ((J : ℝ) / 2)
            + A * Real.sqrt R₀ * (1 - (1 - p s) ^ t)) := by
  obtain ⟨θ, Ccoh, ξ, ω, h4, hadj⟩ := hF.r4
  have hc1 := abs_cadj_lt hadj
  obtain ⟨Cfr, hCfr, hfr⟩ := lax_freshC F hF.r1 hF.r4 hF.r7
  obtain ⟨Cdeg, Cabs, h5⟩ := hF.r5
  obtain ⟨σ, Γ, C8, hσ, hΓ, hgr⟩ := hF.r8
  set c := |cadj S θ| with hcdef
  have hc0 : 0 ≤ c := abs_nonneg _
  have h1c : 0 < 1 - c := by linarith
  set ι0 := (bondOf S).iota (S.V.act y) with hι0
  have hqH : (S.V.act y)ᴴ = S.V.act y := S.V.act_herm y
  have hq0 : S.V.act y ≠ 0 := S.V.act_ne_zero S.cV_pos y hy
  have hι : 0 ≤ ι0 := by rw [hι0, ← Bond.norm_xv_sq hqH hq0]; positivity
  have hcT := S.cV_pos
  have hκX := hF.κX_pos
  obtain ⟨Cstar, eps0, hCs, heps, hbc⟩ := block_consts (c := c)
    (a := F.κX * Real.sqrt (S.V.cT * Cdeg)) (e := F.κX ^ 2 * S.V.cT) (Cd := Cdeg) (C := Ccoh)
    (w := σ ^ 2 / 2) hc0 hc1 (by positivity) (by positivity) (by positivity)
  have hρ1 : 0 < 1 - (1 + c) / 2 := by linarith
  refine ⟨(1 + c) / 2, Cfr, Cstar, eps0, 16 * Real.sqrt ι0 / (1 - (1 + c) / 2),
    max 1 ⌈2 * |C8| / σ ^ 2⌉₊, by positivity, by linarith, hCfr, hCs, heps, by positivity,
    le_max_left _ _, ?_⟩
  intro A p hA s J t R₀ k hs hJ hR₀ hl hJε hp1 hp2 o ho h1
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have := nonempty_aux F hF.r4 hs1
  obtain ⟨hξ, hω, hb⟩ := h4 s hs1
  have hcoh := isCoh_of_nsq (laxGate F hF.r1 s hs1 0) θ hξ hω hs1 hb
  obtain ⟨Sec, Fl, -⟩ := h5 s hs1
  have hW : σ ^ 2 / 2 * (s : ℝ) ^ 2 ≤ F.W s := W_ge_of_growth hσ (hgr s hs1).1
    ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hs))
  obtain ⟨R, rfl⟩ : ∃ R : ℕ, R₀ = R + 1 := ⟨R₀ - 1, by omega⟩
  obtain ⟨hμ0, hμ, hκJ, hρ⟩ := hbc (F.W s) _ s J (R + 2) (R + 1) hs1 hW (by omega) rfl hl hJε
  have hp0 : 0 ≤ p s := (le_min zero_le_one (by positivity)).trans hp1
  obtain ⟨hF1, hF2⟩ := hfr s hs1
  have hfr' := (laxGate F hF.r1 s hs1 0).pow_fresh hp0 hp2 (hF1.mono hp1) (hF2.mono hp1) t
  have hα : 0 ≤ 1 - (1 - p s) ^ t := by
    have : (1 - p s) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have ho' : (o : Hs n) ∈ HL (Iv (-(R : ℤ)) (R + 1)) := by
    have e : -(((R + 1 : ℕ)) : ℤ) + 1 = -(R : ℤ) := by push_cast; ring
    rwa [e] at ho
  have hm := lax_mixed_fib F hF hy hs1 hcoh Fl J hJ hμ0 hμ (ρ := (1 + c) / 2) (R := R) (by omega) hκJ
    (by linarith) (by linarith) t hα hfr'.1 hfr'.2 ho' h1 k
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  set l := Cstar * ((J : ℝ) + 1) ^ ((3 : ℝ) / 2) * Real.sqrt (((R + 1 : ℕ) : ℝ) + 1) / s with hldef
  have hl0 : 0 ≤ l := by rw [hldef]; positivity
  have hμJ : Real.sqrt l ^ J = l ^ ((J : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hl0]; congr 1; ring
  have e1 : Real.sqrt ((R + 2 : ℕ) : ℝ) = Real.sqrt (((R + 1 : ℕ) : ℝ) + 1) := by
    congr 1; push_cast; ring
  have hsqR : Real.sqrt (R : ℝ) ≤ Real.sqrt ((R + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by push_cast; linarith)
  rw [e1, hμJ]
  set ρ := (1 + c) / 2 with hρdef
  set α := 1 - (1 - p s) ^ t with hαdef
  have hρt : 0 ≤ ρ ^ t := by positivity
  have hsι := Real.sqrt_nonneg ι0
  have t1 : Real.sqrt ι0 * (2 * ρ ^ t) ≤ A * ρ ^ t := by
    rw [← mul_assoc, mul_comm (Real.sqrt ι0) 2]; exact mul_le_mul_of_nonneg_right hA hρt
  have t3 : Real.sqrt ι0 * (2 * Real.sqrt R * α) ≤ A * Real.sqrt ((R + 1 : ℕ) : ℝ) * α := by
    have : 2 * Real.sqrt ι0 * Real.sqrt R ≤ A * Real.sqrt ((R + 1 : ℕ) : ℝ) :=
      mul_le_mul hA hsqR (Real.sqrt_nonneg _) (by linarith)
    calc Real.sqrt ι0 * (2 * Real.sqrt R * α) = 2 * Real.sqrt ι0 * Real.sqrt R * α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hα
  have t2 : Real.sqrt ι0 * (2 * (8 / (1 - ρ)) * Real.sqrt (((R + 1 : ℕ) : ℝ) + 1)
      * l ^ ((J : ℝ) / 2)) = 16 * Real.sqrt ι0 / (1 - ρ) * Real.sqrt (((R + 1 : ℕ) : ℝ) + 1)
      * l ^ ((J : ℝ) / 2) := by ring
  calc Real.sqrt ι0 * (2 * ρ ^ t + 2 * (8 / (1 - ρ)) * Real.sqrt (((R + 1 : ℕ) : ℝ) + 1)
        * l ^ ((J : ℝ) / 2) + 2 * Real.sqrt R * α)
      = Real.sqrt ι0 * (2 * ρ ^ t) + Real.sqrt ι0 * (2 * (8 / (1 - ρ))
        * Real.sqrt (((R + 1 : ℕ) : ℝ) + 1) * l ^ ((J : ℝ) / 2))
        + Real.sqrt ι0 * (2 * Real.sqrt R * α) := by ring
    _ ≤ _ := by rw [t2]; linarith

end Mixed

end Kpz.LaxFamily
