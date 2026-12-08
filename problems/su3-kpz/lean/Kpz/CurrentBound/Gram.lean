import Kpz.CurrentBound.Pairing
import Kpz.Estimates
import Kpz.CurrentBound.LocalCurrent

/-!
# lem:column: the norms of `v` and of the adjoint processing

* `gram_aux_site`: Gram matrix of a sum `Σ_t P_t ⊗ Q_t` of Kronecker products;
* `tl_rep`: an operator `X = Σ_t x'_t ⊗ x''_t` on a bond `{y, y'}` with vanishing partial traces
  at both sites equals `Σ_t T(x'_t) ⊗ T(x''_t)` with `T(x) = x - τ(x)1` the traceless part;
  `xcur_rep`, `xcur_tl`: the current `S^y x` is such a sum, with letters independent of the bond;
* `hn_vcur_sq`: `‖v‖² = 2 α_n |Reg| d` (lem:fresh; the manuscript's `‖v‖² = 2α_n` in normalized
  norms) and `ptr_vcur`: `τ_site v = 0`;
* `spect`: lem:fresh with spectator sites: for `O` with traceless letter at site `p`,
  `‖τ_p(𝐕_p (1⊗O) 𝐕_p^*)‖² = α_n ‖1⊗O‖²`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.CurrentBound

open Kpz.Rows.Finite

open Kpz.Lax

/-! ### Kronecker sums -/

section Kron

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma trace_aux_mul_site (M : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    trace (auxHom α β M * siteHom α β Y) = trace M * trace Y := by
  rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    trace_kronecker]

lemma gram_aux_site {T : Type*} [Fintype T] (P : T → Matrix α α ℂ) (Q : T → Matrix β β ℂ) :
    trace ((∑ t, auxHom α β (P t) * siteHom α β (Q t))ᴴ
        * ∑ t, auxHom α β (P t) * siteHom α β (Q t))
      = ∑ t, ∑ t', trace ((P t)ᴴ * P t') * trace ((Q t)ᴴ * Q t') := by
  rw [conjTranspose_sum, Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [conjTranspose_mul, conjTranspose_auxHom, conjTranspose_siteHom]
  simp only [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    trace_kronecker]

lemma ptrS_aux_mul_site [Nonempty β] (M : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    ptrS (auxHom α β M * siteHom α β Y) = (((Fintype.card β : ℂ))⁻¹ * trace Y) • M := by
  ext i i'
  simp only [ptrS, auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, kronecker_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply]
  rw [← Finset.mul_sum]
  ring

end Kron

/-! ### Traceless parts and bond operators -/

variable {d : ℕ} [NeZero d]

/-- The traceless part `T(x) = x - (d⁻¹ Tr x) 1`. -/
def tl (x : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := x - ((d : ℂ)⁻¹ * trace x) • 1

lemma trace_tl (x : Matrix (Fin d) (Fin d) ℂ) : trace (tl x) = 0 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [tl, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp <;> ring

section Bond

variable {r : ℕ}

lemma loc_inj (j : Fin r) {o : Matrix (Fin d) (Fin d) ℂ} (h : loc j o = 0) : o = 0 := by
  ext a b
  have := congrFun (congrFun h (fun _ => a)) (Function.update (fun _ => a) j b)
  rw [loc_apply_update] at this
  simpa using this

lemma ptr_loc_loc_left {y y' : Fin r} (hyy : y ≠ y') (a b : Matrix (Fin d) (Fin d) ℂ) :
    (siteMU y).ptr (loc y a * loc y' b) = ((d : ℂ)⁻¹ * trace a) • loc y' b := by
  rw [(siteMU y).ptr_mul_right (comm_loc_of_ne (Ne.symm hyy) b), ptr_loc_self, smul_mul_assoc,
    Matrix.one_mul]

lemma ptr_loc_loc_right {y y' : Fin r} (hyy : y ≠ y') (a b : Matrix (Fin d) (Fin d) ℂ) :
    (siteMU y').ptr (loc y a * loc y' b) = ((d : ℂ)⁻¹ * trace b) • loc y a := by
  rw [(siteMU y').ptr_mul_left (comm_loc_of_ne hyy a), ptr_loc_self, mul_smul_comm,
    Matrix.mul_one]

/-- A bond operator with vanishing partial traces at both sites has only traceless letters. -/
lemma tl_rep {y y' : Fin r} (hyy : y ≠ y') {T : Type*} [Fintype T]
    (a b : T → Matrix (Fin d) (Fin d) ℂ)
    (h1 : (siteMU y).ptr (∑ t, loc y (a t) * loc y' (b t)) = 0)
    (h2 : (siteMU y').ptr (∑ t, loc y (a t) * loc y' (b t)) = 0) :
    ∑ t, loc y (a t) * loc y' (b t) = ∑ t, loc y (tl (a t)) * loc y' (tl (b t)) := by
  set c : T → ℂ := fun t => (d : ℂ)⁻¹ * trace (a t) with hc
  set e : T → ℂ := fun t => (d : ℂ)⁻¹ * trace (b t) with he
  have S1 : ∑ t, c t • b t = 0 := by
    apply loc_inj y'
    rw [MU.ptr_sum] at h1
    simp_rw [ptr_loc_loc_left hyy] at h1
    rw [loc_sum]
    simp_rw [loc_smul]
    exact h1
  have S2 : ∑ t, e t • a t = 0 := by
    apply loc_inj y
    rw [MU.ptr_sum] at h2
    simp_rw [ptr_loc_loc_right hyy] at h2
    rw [loc_sum]
    simp_rw [loc_smul]
    exact h2
  have S3 : ∑ t, c t * e t = 0 := by
    have h := congrArg trace S1
    rw [trace_sum, trace_zero] at h
    simp_rw [trace_smul, smul_eq_mul] at h
    have : ∑ t, c t * e t = (d : ℂ)⁻¹ * ∑ t, c t * trace (b t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [he]; ring
    rw [this, h, mul_zero]
  have hexp : ∀ t, loc y (tl (a t)) * loc y' (tl (b t)) = loc y (a t) * loc y' (b t)
      - loc y (e t • a t) - loc y' (c t • b t) + (c t * e t) • (1 : Matrix (Cfg d r) (Cfg d r) ℂ) := by
    intro t
    simp only [tl, loc_sub, loc_smul, loc_one, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc,
      mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul]
    simp only [hc, he, smul_sub, smul_smul, mul_comm ((d : ℂ)⁻¹ * trace (b t))]
    abel
  rw [Finset.sum_congr rfl fun t _ => hexp t]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← loc_sum, ← loc_sum, S1, S2, ← Finset.sum_smul, S3, loc_zero, loc_zero, zero_smul, sub_zero,
    sub_zero, add_zero]

lemma gram_loc_loc {y y' : Fin r} (hyy : y ≠ y') {T : Type*} [Fintype T]
    (a b : T → Matrix (Fin d) (Fin d) ℂ) :
    trace ((∑ t, loc y (a t) * loc y' (b t))ᴴ * ∑ t, loc y (a t) * loc y' (b t))
      = (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * (d : ℂ) ^ r
        * ∑ t, ∑ t', trace ((a t)ᴴ * a t') * trace ((b t)ᴴ * b t') := by
  rw [conjTranspose_sum, Matrix.sum_mul, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_sum, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  have e : (loc y (a t) * loc y' (b t))ᴴ * (loc y (a t') * loc y' (b t'))
      = loc y ((a t)ᴴ * a t') * loc y' ((b t)ᴴ * b t') := by
    rw [conjTranspose_mul, conjTranspose_loc, conjTranspose_loc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (loc y (a t)ᴴ), loc_mul_loc, ← Matrix.mul_assoc, loc_comm (Ne.symm hyy),
      Matrix.mul_assoc, loc_mul_loc]
  rw [e, trace_loc_loc hyy]
  ring

/-- The scalar `i/√χ` of the current. -/
def cq (q : Matrix (Fin d) (Fin d) ℂ) : ℂ := (((Real.sqrt (chi q) : ℝ) : ℂ))⁻¹ * Complex.I

/-- Left letters of the current: `S^y x = Σ_t loc_y(xa_t) loc_{y'}(xb_t)`. -/
def xa (q : Matrix (Fin d) (Fin d) ℂ) (t : Bool × Fin d × Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  if t.1 then cq q • (q * eu t.2.1 t.2.2) else -(cq q • eu t.2.1 t.2.2)

/-- Right letters of the current. -/
def xb (q : Matrix (Fin d) (Fin d) ℂ) (t : Bool × Fin d × Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  if t.1 then eu t.2.2 t.2.1 else q * eu t.2.2 t.2.1

/-- The current is a sum of bond products `Σ_t loc_y(a_t) loc_{y'}(b_t)`. -/
lemma xcur_rep (q : Matrix (Fin d) (Fin d) ℂ) {y y' : Fin r} (hyy : y ≠ y') :
    xcur q y y' = ∑ t, loc y (xa q t) * loc y' (xb q t) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [xa, xb, if_true, Bool.false_eq_true, if_false]
  unfold xcur jcur Psw Kpz.Lax.swap
  simp only [siteMU_E, Fintype.sum_prod_type]
  rw [smul_smul, ← cq, Matrix.sub_mul, Matrix.mul_sum, Matrix.mul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_sum, Matrix.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [← Matrix.mul_assoc, loc_mul_loc, ← Matrix.mul_assoc, loc_comm (Ne.symm hyy),
    Matrix.mul_assoc, loc_mul_loc, loc_smul, loc_neg, loc_smul, smul_mul_assoc, neg_mul,
    smul_mul_assoc, smul_sub, sub_eq_add_neg]

/-- The current with traceless letters (lem:charge-current(iii)). -/
lemma xcur_tl (q : Matrix (Fin d) (Fin d) ℂ) {y y' : Fin r} (hyy : y ≠ y') :
    xcur q y y' = ∑ t, loc y (tl (xa q t)) * loc y' (tl (xb q t)) := by
  rw [xcur_rep q hyy]
  refine tl_rep hyy _ _ ?_ ?_
  · rw [← xcur_rep q hyy, xcur, MU.ptr_smul, ptr_jcur_left hyy, smul_zero]
  · rw [← xcur_rep q hyy, xcur, MU.ptr_smul, ptr_jcur_right hyy, smul_zero]

end Bond

/-! ### The vector `v` -/

section V

variable {s n : ℕ}

lemma ptr_vOf {T : Type*} [Fintype T] (x' x'' : T → Matrix (Fin d) (Fin d) ℂ)
    (h' : ∀ t, trace (x' t) = 0) :
    (Us (d := d) (s := s) (n := n)).ptr (vOf x' x'') = 0 := by
  rw [vOf, MU.ptr_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Us_ptr, ptrS_aux_mul_site, h', mul_zero, zero_smul, map_zero]

lemma trace_vOf {T : Type*} [Fintype T] (hd : 2 ≤ d) (x' x'' : T → Matrix (Fin d) (Fin d) ℂ)
    (h'' : ∀ t, trace (x'' t) = 0) :
    trace ((vOf (s := s) (n := n) x' x'')ᴴ * vOf x' x'')
      = (Kpz.alpha d s n : ℂ) * (Fintype.card (Reg d s n) : ℂ) * (d : ℂ)⁻¹
        * ∑ t, ∑ t', trace ((x' t)ᴴ * x' t') * trace ((x'' t)ᴴ * x'' t') := by
  have hR : (Fintype.card (Reg d s n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [vOf, gram_aux_site, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t' _ => ?_
  have h := fresh (s := s) (n := n) hd _ _ (h'' t) (h'' t')
  have e : trace ((PhiF (s := s) (n := n) (x'' t))ᴴ * PhiF (x'' t'))
      = (Fintype.card (Reg d s n) : ℂ) * ((Kpz.alpha d s n : ℂ) * (((d : ℂ))⁻¹
        * trace ((x'' t)ᴴ * x'' t'))) := by
    rw [← h, ← mul_assoc, mul_inv_cancel₀ hR, one_mul]
  rw [e]
  ring

/-- The vector `v` of the current. -/
def vcur (s n : ℕ) (q : Matrix (Fin d) (Fin d) ℂ) : Mt d s n :=
  vOf (fun t => tl (xa q t)) (fun t => tl (xb q t))

lemma ptr_vcur (q : Matrix (Fin d) (Fin d) ℂ) :
    (Us (d := d) (s := s) (n := n)).ptr (vcur s n q) = 0 :=
  ptr_vOf _ _ fun _ => trace_tl _

/-- `‖v‖² = 2 α_n |Reg| d` for the current (proof of lem:column: `‖v‖² = 2α_n` in normalized norms). -/
theorem hn_vcur_sq (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hqt : trace q = 0) :
    hn (vcur s n q) ^ 2 = 2 * Kpz.alpha d s n * (Fintype.card (Reg d s n) : ℝ) * d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  set S := ∑ t, ∑ t', trace ((tl (xa q t))ᴴ * tl (xa q t')) * trace ((tl (xb q t))ᴴ * tl (xb q t'))
    with hSdef
  have hS := gram_loc_loc h01 (fun t => tl (xa q t)) (fun t => tl (xb q t))
  rw [← xcur_tl q h01, ← hSdef] at hS
  have hn2 : hn (xcur q (0 : Fin 2) 1) ^ 2 = 2 * (d : ℝ) ^ 2 := by
    rw [hn_xcur hqH hq0 hqt h01, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  rw [hn_sq, hS] at hn2
  have e1 : (d : ℂ)⁻¹ * (d : ℂ)⁻¹ * (d : ℂ) ^ 2 = ((1 : ℝ) : ℂ) := by
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    push_cast; field_simp <;> ring
  rw [e1, Complex.re_ofReal_mul, one_mul] at hn2
  rw [vcur, hn_sq, trace_vOf hd _ _ fun _ => trace_tl _, ← hSdef]
  have e2 : (Kpz.alpha d s n : ℂ) * (Fintype.card (Reg d s n) : ℂ) * (d : ℂ)⁻¹
      = ((Kpz.alpha d s n * (Fintype.card (Reg d s n) : ℝ) * (d : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e2, Complex.re_ofReal_mul, hn2]
  field_simp <;> ring

end V

/-! ### lem:fresh with spectator sites -/

section Spect

variable {s n r : ℕ}

lemma comm_sEmb_siteHom (p : Fin r) {Q : Matrix (Cfg d r) (Cfg d r) ℂ} (hQ : (siteMU p).Comm Q)
    (Z : Mt d s n) : Commute (sEmb p Z) (siteHom (Reg d s n) (Cfg d r) Q) := by
  refine kron_induction (α := Reg d s n) (β := Fin d) (sEmb p)
    (fun W => Commute W (siteHom (Reg d s n) (Cfg d r) Q))
    (Commute.zero_left _) (fun x y hx hy => hx.add_left hy) (fun c x hx => hx.smul_left c)
    (fun M Y => ?_) Z
  rw [sEmb_aux, sEmb_site]
  refine Commute.mul_left (aux_site_comm M Q) ?_
  show siteHom (Reg d s n) (Cfg d r) (loc p Y) * siteHom (Reg d s n) (Cfg d r) Q
    = siteHom (Reg d s n) (Cfg d r) Q * siteHom (Reg d s n) (Cfg d r) (loc p Y)
  rw [← map_mul, ← map_mul, comm_loc_iff p hQ Y]

lemma trace_comm_loc (p : Fin r) {Q : Matrix (Cfg d r) (Cfg d r) ℂ} (hQ : (siteMU p).Comm Q)
    (Y : Matrix (Fin d) (Fin d) ℂ) : trace (Q * loc p Y) = ((d : ℂ)⁻¹ * trace Y) * trace Q := by
  rw [← (siteMU p).trace_ptr, (siteMU p).ptr_mul_left hQ, ptr_loc_self, mul_smul_comm,
    Matrix.mul_one, trace_smul, smul_eq_mul]

/-- **lem:fresh with spectators**: for `O` whose letter at site `p` is traceless,
`‖τ_p(𝐕_p (1 ⊗ O) 𝐕_p^*)‖² = α_n ‖1 ⊗ O‖²` (the second map of lem:fresh, tensored with the
identity on the other sites). -/
theorem spect (hd : 2 ≤ d) (p : Fin r) (O : Matrix (Cfg d r) (Cfg d r) ℂ)
    (hO : (siteMU p).ptr O = 0) :
    hn ((Ub (s := s) (n := n) p).ptr (Vj p * siteHom (Reg d s n) (Cfg d r) O * (Vj p)ᴴ)) ^ 2
      = Kpz.alpha d s n * hn (siteHom (Reg d s n) (Cfg d r) O) ^ 2 := by
  set o : Fin d × Fin d → Matrix (Cfg d r) (Cfg d r) ℂ := fun i => (siteMU p).entr O i.1 i.2
    with ho
  set Y : Fin d × Fin d → Matrix (Fin d) (Fin d) ℂ := fun i => Yt i.1 i.2 with hY
  have hoc : ∀ i, (siteMU p).Comm (o i) := fun i => (siteMU p).commF_entr O i.1 i.2
  have hOY : O = ∑ i, o i * loc p (Y i) := by
    have h1 := ((siteMU p).blk_entr O).symm
    have h2 := (siteMU p).sum_entr_diag O
    rw [hO, smul_zero] at h2
    unfold MU.blk at h1
    simp only [siteMU_E] at h1
    rw [Fintype.sum_prod_type]
    simp only [ho, hY, Yt, loc_sub, loc_smul, loc_one, Matrix.mul_sub, mul_smul_comm,
      Matrix.mul_one, Finset.sum_sub_distrib]
    have h3 : ∑ a, ∑ b, (if a = b then ((d : ℂ))⁻¹ else 0) • (siteMU p).entr O a b = 0 := by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.smul_sum, h2, smul_zero]
    rw [h3, sub_zero]
    exact h1
  -- the processed operator
  have hout : (Ub (s := s) (n := n) p).ptr (Vj p * siteHom (Reg d s n) (Cfg d r) O * (Vj p)ᴴ)
      = ∑ i, auxHom (Reg d s n) (Cfg d r) (PsiF (s := s) (n := n) (Y i))
          * siteHom (Reg d s n) (Cfg d r) (o i) := by
    conv_lhs => rw [hOY]
    rw [map_sum, Matrix.mul_sum, Matrix.sum_mul, MU.ptr_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e0 : Vj (s := s) (n := n) p * siteHom (Reg d s n) (Cfg d r) (loc p (Y i)) * (Vj p)ᴴ
        = sEmb p (Vst d s n * siteHom (Reg d s n) (Fin d) (Y i) * (Vst d s n)ᴴ) := by
      rw [Vj_eq_sEmb, conjTranspose_sEmb, ← sEmb_site, ← map_mul, ← map_mul]
    have hc' : Commute (Vj (s := s) (n := n) p) (siteHom (Reg d s n) (Cfg d r) (o i)) := by
      rw [Vj_eq_sEmb]; exact comm_sEmb_siteHom p (hoc i) _
    have e1 : Vj (s := s) (n := n) p * (siteHom (Reg d s n) (Cfg d r) (o i)
          * siteHom (Reg d s n) (Cfg d r) (loc p (Y i))) * (Vj p)ᴴ
        = siteHom (Reg d s n) (Cfg d r) (o i)
          * (Vj p * siteHom (Reg d s n) (Cfg d r) (loc p (Y i)) * (Vj p)ᴴ) := by
      rw [← Matrix.mul_assoc, hc'.eq]; simp only [Matrix.mul_assoc]
    rw [map_mul, e1, e0, (Ub p).ptr_mul_left (Ub_comm_siteHom p (hoc i)), sEmb_ptr, Us_ptr,
      sEmb_aux, aux_site_comm]
    rfl
  -- the two Gram sums
  have hOO : trace (Oᴴ * O)
      = ∑ i, ∑ j, ((d : ℂ)⁻¹ * trace ((Y i)ᴴ * Y j)) * trace ((o i)ᴴ * o j) := by
    conv_lhs => rw [hOY]
    rw [conjTranspose_sum, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hQ : (siteMU p).Comm ((o i)ᴴ * o j) :=
      MU.comm_mul _ (comm_conjTranspose_of (siteMU_star p) (hoc i)) (hoc j)
    rw [conjTranspose_mul, conjTranspose_loc,
      show loc p (Y i)ᴴ * (o i)ᴴ * (o j * loc p (Y j)) = loc p (Y i)ᴴ * ((o i)ᴴ * o j) * loc p (Y j)
        by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_cycle, loc_mul_loc, Matrix.trace_mul_comm (loc p _), trace_comm_loc p hQ,
      Matrix.trace_mul_comm (Y j)]
  have hR : (Fintype.card (Reg d s n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hGram : trace ((∑ i, auxHom (Reg d s n) (Cfg d r) (PsiF (s := s) (n := n) (Y i))
          * siteHom (Reg d s n) (Cfg d r) (o i))ᴴ
        * ∑ i, auxHom (Reg d s n) (Cfg d r) (PsiF (s := s) (n := n) (Y i))
          * siteHom (Reg d s n) (Cfg d r) (o i))
      = (((Fintype.card (Reg d s n) : ℝ) * Kpz.alpha d s n : ℝ) : ℂ) * trace (Oᴴ * O) := by
    rw [gram_aux_site, hOO, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := fresh' (s := s) (n := n) hd (Y i) (Y j) (trace_Yt _ _) (trace_Yt _ _)
    have e : trace ((PsiF (s := s) (n := n) (Y i))ᴴ * PsiF (Y j))
        = (Fintype.card (Reg d s n) : ℂ) * ((Kpz.alpha d s n : ℂ) * (((d : ℂ))⁻¹
          * trace ((Y i)ᴴ * Y j))) := by
      rw [← h, ← mul_assoc, mul_inv_cancel₀ hR, one_mul]
    rw [e]
    push_cast
    ring
  rw [hout, hn_sq, hGram, Complex.re_ofReal_mul, hn_sq_siteHom, hn_sq]
  ring

end Spect

end Kpz.CurrentBound
