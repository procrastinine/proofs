import Kpz.Singlet.BondComm
import Kpz.Singlet.Walk

/-!
# Diagonal vectors in the word space

A real function `f` of the infinite configuration `ω : ℤ → Fin d` that depends only on the
letters in a frame `[a, a+r)` is a diagonal operator of the local algebra of the frame, hence a
vector of `ℋ` (sec:hidden, "we regard `σ_j` as a bounded diagonal operator").

* `rd a r ω`, `ex a r u`: the configuration of the frame read off from `ω`, and its extension
  by the letter `0`; `DepOn f a r`: `f` depends only on the letters in `[a, a+r)`.
* `dvec f a r = Setting.emb a r (diag(f))`; `dvec_frame`: it does not depend on the frame
  (`padL_diagonal`: padding a diagonal matrix gives the diagonal matrix of the composed
  function); `Sh_dvec`: translation; `dvec_sub`, `dvec_const`.
* `inner_dvec`, `norm_dvec_sq`, `tau_dvec`: inner products and the trace are averages over the
  uniform configurations of the frame (`Kpz.Singlet.avg`).
* `dvec_apply_eq_zero`: if `f` has mean zero in the letter at `x`, the coefficients of
  `dvec f a r` on the words with the identity letter at `x` vanish.
* For the Temperley–Lieb bond `tlB = sBond 1`: `adB_dvec` (the bond commutator of a diagonal
  vector is the matrix commutator `[e_i, diag F]`), `comm_tl_diag_eq_zero` (it vanishes if `F` is
  invariant under the moves of `e_i`), `norm_emb_comm_sq_le` (its square norm is at most
  `4B²d` times the probability of the configurations where `F` is not invariant, if `|F| ≤ B`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Matrix Filter Topology Kpz.Setting Kpz.Rows Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

/-- Infinite configurations (two-sided words of letters). -/
abbrev ICfg (d : ℕ) := ℤ → Fin d

/-- The configuration of the frame `[a, a+r)` read off from `ω`. -/
def rd (a : ℤ) (r : ℕ) (ω : ICfg d) : Config d r := fun i => ω (a + i)

/-- The extension of a configuration of the frame `[a, a+r)` by the letter `0`. -/
def ex (a : ℤ) (r : ℕ) (u : Config d r) : ICfg d :=
  fun x => if h : a ≤ x ∧ x < a + r then u ⟨(x - a).toNat, by omega⟩ else 0

lemma ex_apply (a : ℤ) (r : ℕ) (u : Config d r) (i : Fin r) : ex a r u (a + i) = u i := by
  unfold ex
  rw [dif_pos (by omega)]
  congr 1; ext; simp

lemma rd_ex (a : ℤ) (r : ℕ) (u : Config d r) : rd a r (ex a r u) = u := by
  funext i; exact ex_apply a r u i

/-- `f` depends only on the letters in `[a, a+r)`. -/
def DepOn (f : ICfg d → ℝ) (a : ℤ) (r : ℕ) : Prop :=
  ∀ ω ω' : ICfg d, (∀ i : Fin r, ω (a + i) = ω' (a + i)) → f ω = f ω'

lemma DepOn.mono {f : ICfg d → ℝ} {a : ℤ} {r : ℕ} (hf : DepOn f a r) {a' : ℤ} {r' : ℕ}
    (h1 : a' ≤ a) (h2 : a + r ≤ a' + r') : DepOn f a' r' := by
  intro ω ω' h
  refine hf ω ω' fun i => ?_
  have := h ⟨(a + i - a').toNat, by omega⟩
  simp only at this
  rwa [show a' + ((a + i - a').toNat : ℤ) = a + i by omega] at this

lemma DepOn.eq_rd {f : ICfg d → ℝ} {a : ℤ} {r : ℕ} (hf : DepOn f a r) (ω : ICfg d) :
    f (ex a r (rd a r ω)) = f ω :=
  hf _ _ fun i => by rw [ex_apply]; rfl

/-! ### Diagonal matrices and padding -/

lemma diagonal_eq_sum {r : ℕ} (G : Config d r → ℂ) :
    Matrix.diagonal G = ∑ u, G u • CurrentBound.tpv (fun i => eu (u i) (u i)) := by
  ext w w'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, CurrentBound.tpv, eu_apply,
    Finset.prod_boole, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single w]
  · by_cases h : w = w'
    · subst h; simp
    · rw [if_neg h, if_neg]; · simp
      intro hc; exact h (funext fun i => ((hc i (Finset.mem_univ _)).1).symm.trans
        (hc i (Finset.mem_univ _)).2)
  · intro u _ hu
    rw [if_neg, mul_zero]
    intro hc; exact hu (funext fun i => (hc i (Finset.mem_univ _)).1)
  · simp

/-- Padding a diagonal matrix gives the diagonal matrix of the composed function. -/
theorem padL_diagonal {r L o : ℕ} (hL : o + r ≤ L) (b : ℤ) (G : Config d r → ℂ) :
    padL d b L o r (Matrix.diagonal G) =
      Matrix.diagonal fun w : Config d L => G fun i : Fin r => w ⟨o + i, by omega⟩ := by
  rw [diagonal_eq_sum, map_sum]
  simp_rw [map_smul, padL_apply, toMat_emb_tpv hL]
  ext w w'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, CurrentBound.tpv, Matrix.diagonal_apply]
  have key : ∀ u : Config d r, (∏ j : Fin L, padF L o (fun i => eu (u i) (u i)) j (w j) (w' j)) =
      if w = w' ∧ u = (fun i : Fin r => w ⟨o + i, by omega⟩) then 1 else 0 := by
    intro u
    by_cases hc : w = w' ∧ u = (fun i : Fin r => w ⟨o + i, by omega⟩)
    · rw [if_pos hc]
      obtain ⟨rfl, rfl⟩ := hc
      refine Finset.prod_eq_one fun j _ => ?_
      unfold padF
      by_cases h1 : o ≤ (j : ℕ) ∧ (j : ℕ) < o + r
      · rw [dif_pos h1]; dsimp only; rw [eu_apply, if_pos]
        have e2 : (⟨o + ((j : ℕ) - o), by omega⟩ : Fin L) = j := Fin.ext (by simp; omega)
        simp only [e2, and_self]
      · rw [dif_neg h1, Matrix.one_apply, if_pos rfl]
    · rw [if_neg hc]
      by_cases hww : w = w'
      · subst hww
        have hu : ∃ i : Fin r, u i ≠ w ⟨o + i, by omega⟩ := by
          by_contra hn; push Not at hn; exact hc ⟨rfl, funext hn⟩
        obtain ⟨i, hi⟩ := hu
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨o + i, by omega⟩ : Fin L)) ?_
        unfold padF
        rw [dif_pos (by simp)]; dsimp only; rw [eu_apply, if_neg]
        have e2 : (⟨o + (i : ℕ) - o, by omega⟩ : Fin r) = i := Fin.ext (by simp)
        rw [e2]; exact fun h => hi h.1
      · obtain ⟨j, hj⟩ : ∃ j, w j ≠ w' j := by
          by_contra hn; push Not at hn; exact hww (funext hn)
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        unfold padF
        by_cases h1 : o ≤ (j : ℕ) ∧ (j : ℕ) < o + r
        · rw [dif_pos h1]; dsimp only; rw [eu_apply, if_neg]; exact fun h => hj (h.1.symm.trans h.2)
        · rw [dif_neg h1, Matrix.one_apply, if_neg hj]
  simp_rw [key]
  by_cases h : w = w'
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single (fun i : Fin r => w ⟨o + i, by omega⟩)]
    · simp
    · intro u _ hu; rw [if_neg (fun hc => hu hc.2), mul_zero]
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun u _ => by rw [if_neg (fun hc => h hc.1), mul_zero]

/-! ### Diagonal vectors -/

/-- The diagonal vector of `f` in the frame `[a, a+r)`. -/
def dvec (f : ICfg d → ℝ) (a : ℤ) (r : ℕ) : Hs d :=
  Setting.emb a r (Matrix.diagonal fun u => ((f (ex a r u) : ℝ) : ℂ))

lemma dvec_mem (f : ICfg d → ℝ) (a : ℤ) (r : ℕ) : dvec f a r ∈ HL (Iv a r) := emb_mem _ _

lemma dvec_mem_Loc (f : ICfg d → ℝ) (a : ℤ) (r : ℕ) : dvec f a r ∈ Loc d := emb_mem_Loc _ _ _

/-- The diagonal vector does not depend on the frame. -/
theorem dvec_frame {f : ICfg d → ℝ} {a : ℤ} {r : ℕ} (hf : DepOn f a r) {a' : ℤ} {r' : ℕ}
    (h1 : a' ≤ a) (h2 : a + r ≤ a' + r') : dvec f a r = dvec f a' r' := by
  obtain ⟨o, rfl⟩ : ∃ o : ℕ, a = a' + o := ⟨(a - a').toNat, by omega⟩
  have hL : o + r ≤ r' := by omega
  unfold dvec
  rw [← emb_padL hL a', padL_diagonal hL]
  congr 1
  refine congrArg Matrix.diagonal (funext fun w => ?_)
  refine congrArg (fun x : ℝ => (x : ℂ)) (hf _ _ fun i => ?_)
  rw [ex_apply]
  have := ex_apply a' r' w ⟨o + i, by omega⟩
  simp only at this
  rw [show a' + ((o + (i : ℕ) : ℕ) : ℤ) = a' + o + i by push_cast; ring] at this
  exact this.symm

lemma dvec_sub (f g : ICfg d → ℝ) (a : ℤ) (r : ℕ) :
    dvec (fun ω => f ω - g ω) a r = dvec f a r - dvec g a r := by
  unfold dvec; rw [← Setting.emb_sub]; congr 1; ext w w'
  simp only [Matrix.diagonal_apply, Matrix.sub_apply]; split_ifs <;> push_cast <;> ring

lemma dvec_add (f g : ICfg d → ℝ) (a : ℤ) (r : ℕ) :
    dvec (fun ω => f ω + g ω) a r = dvec f a r + dvec g a r := by
  unfold dvec; rw [← Setting.emb_add]; congr 1; ext w w'
  simp only [Matrix.diagonal_apply, Matrix.add_apply]; split_ifs <;> push_cast <;> ring

lemma dvec_smul (c : ℝ) (f : ICfg d → ℝ) (a : ℤ) (r : ℕ) :
    dvec (fun ω => c * f ω) a r = (c : ℂ) • dvec f a r := by
  unfold dvec; rw [← Setting.emb_smul]; congr 1; ext w w'
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring

lemma dvec_const (c : ℝ) (a : ℤ) (r : ℕ) : dvec (fun _ => c) a r = (c : ℂ) • (Setting.one : Hs d) := by
  have : dvec (d := d) (fun _ => c) a r = dvec (fun _ => c * 1) a r := by simp
  rw [this, dvec_smul]
  refine congrArg (fun x => (c : ℂ) • x) ?_
  unfold dvec
  rw [Fibre.one_eq_emb a r]
  congr 1

/-- Translation of a diagonal vector. -/
theorem Sh_dvec (f : ICfg d → ℝ) (a n : ℤ) (r : ℕ) :
    Sh n (dvec f a r) = dvec (fun ω => f fun x => ω (x + n)) (a + n) r := by
  unfold dvec
  rw [Sh_emb]
  congr 2; funext u; congr 2
  funext x
  unfold ex
  by_cases h : a ≤ x ∧ x < a + r
  · rw [dif_pos h, dif_pos (by omega)]; congr 1; ext; simp only [Fin.val_mk]; congr 1; ring
  · rw [dif_neg h, dif_neg (by omega)]

lemma DepOn.shift {f : ICfg d → ℝ} {a : ℤ} {r : ℕ} (hf : DepOn f a r) (n : ℤ) :
    DepOn (fun ω => f fun x => ω (x + n)) (a + n) r := by
  intro ω ω' h
  refine hf _ _ fun i => ?_
  have := h i
  rwa [show a + n + i = a + i + n by ring] at this

/-! ### Inner products and the trace -/

lemma trace_diag_mul_diag {r : ℕ} (F G : Config d r → ℂ) :
    trace ((Matrix.diagonal F)ᴴ * Matrix.diagonal G) = ∑ u, star (F u) * G u := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  rfl

/-- Inner products of diagonal vectors on one frame are averages. -/
theorem inner_dvec (f g : ICfg d → ℝ) (a : ℤ) (r : ℕ) :
    ⟪dvec f a r, dvec g a r⟫_ℂ = ((avg fun u : Config d r => f (ex a r u) * g (ex a r u) : ℝ) : ℂ) := by
  unfold dvec
  rw [inner_emb, trace_diag_mul_diag, avg]
  push_cast
  rw [div_eq_inv_mul]
  congr 1

theorem norm_dvec_sq (f : ICfg d → ℝ) (a : ℤ) (r : ℕ) :
    ‖dvec f a r‖ ^ 2 = avg fun u : Config d r => f (ex a r u) ^ 2 := by
  have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (dvec f a r)
  rw [inner_dvec] at h2
  rw [← h2]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  congr 1; funext u; ring

theorem tau_dvec (f : ICfg d → ℝ) (a : ℤ) (r : ℕ) :
    tau (dvec f a r) = ((avg fun u : Config d r => f (ex a r u) : ℝ) : ℂ) := by
  have h1 : (Setting.one : Hs d) = dvec (fun _ => 1) a r := by rw [dvec_const]; simp
  rw [tau_eq_inner, h1, inner_dvec]
  simp

/-! ### Coefficients on words with an identity letter -/

lemma sum_update_complex {r : ℕ} (i : Fin r) (G : Config d r → ℂ) :
    ∑ u, G u = ∑ u, (∑ a, G (Function.update u i a)) / d := by
  have key : ∑ w : Config d r, ∑ a, G (Function.update w i a) =
      ∑ w : Config d r, ∑ _a : Fin d, G w := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let Φ : Config d r × Fin d → Config d r × Fin d :=
      fun p => (Function.update p.1 i p.2, p.1 i)
    have hΦ : Function.Involutive Φ := fun p => by
      simp only [Φ, Function.update_idem, Function.update_self, Function.update_eq_self]
    exact Fintype.sum_equiv hΦ.toPerm _ _ (fun p => rfl)
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [← Finset.sum_div, key]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hd']

lemma Fv_diag_update {r : ℕ} (v : Fin r → Lt d) {i : Fin r} (hv : v i = 0) (u : Config d r)
    (a : Fin d) : Fv v (Function.update u i a) (Function.update u i a) = Fv v u u := by
  unfold Fv CurrentBound.tpv
  dsimp only
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; rw [hv, fL_zero]; simp [Matrix.one_apply]
  · rw [Function.update_of_ne hj]

/-- If `F` has mean zero in the letter at site `i`, the coefficients of `diag(F)` on the
products with the identity letter at `i` vanish. -/
lemma cf_diagonal_eq_zero {r : ℕ} (F : Config d r → ℂ) {i : Fin r}
    (hF : ∀ u, ∑ a, F (Function.update u i a) = 0) (v : Fin r → Lt d) (hv : v i = 0) :
    cf v (Matrix.diagonal F) = 0 := by
  unfold cf
  have e : trace ((Fv v)ᴴ * Matrix.diagonal F) = ∑ u, star (Fv v u u) * F u := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rw [e, sum_update_complex i]
  simp_rw [Fv_diag_update v hv, ← Finset.mul_sum, hF]
  simp

/-- If `f` has mean zero in the letter at site `x`, then the coefficients of `dvec f a r` on
the words with the identity letter at `x` vanish. -/
theorem dvec_apply_eq_zero {f : ICfg d → ℝ} {a : ℤ} {r : ℕ} {x : ℤ}
    (hx : a ≤ x ∧ x < a + r)
    (hf : ∀ ω : ICfg d, ∑ c : Fin d, f (Function.update ω x c) = 0)
    {w : Word d} (hw : w x = 0) : (dvec f a r : Word d → ℂ) w = 0 := by
  by_cases hs : SuppIn (Iv a r) w
  · obtain ⟨v, rfl⟩ := suppIn_iff_exists.1 hs
    unfold dvec
    rw [emb_apply_wd]
    set i : Fin r := ⟨(x - a).toNat, by omega⟩
    have hxi : x = a + i := by simp [i]; omega
    refine cf_diagonal_eq_zero _ (i := i) (fun u => ?_) v ?_
    · have e : ∀ c : Fin d, ex a r (Function.update u i c) = Function.update (ex a r u) x c := by
        intro c; funext y
        by_cases hy : y = x
        · subst hy; rw [Function.update_self, hxi, ex_apply, Function.update_self]
        · rw [Function.update_of_ne hy]
          unfold ex
          split_ifs with h
          · rw [Function.update_of_ne]
            intro hc; apply hy; rw [hxi]; have := congrArg Fin.val hc; simp at this; omega
          · rfl
      simp_rw [e]
      exact_mod_cast hf (ex a r u)
    · have := wd_apply_add a v i
      rw [← hxi, hw] at this; exact this.symm
  · unfold dvec; exact emb_apply_out a _ hs

/-! ### The Temperley–Lieb bond -/

variable (d) in
/-- The Temperley–Lieb chain as a bond of the general chain: `e = Σ_{a,b} |aa⟩⟨bb|`
(def:singlet with `J = 1`, lem:alternating). -/
abbrev tlB : Bond d := sBond (1 : Matrix (Fin d) (Fin d) ℂ)

lemma bondF_tlB {b : ℤ} {L : ℕ} {x : ℤ} (hx : b ≤ x ∧ x + 1 < b + L) :
    (tlB d).bondF b L x = tl (⟨(x - b).toNat, by omega⟩ : Fin L) ⟨(x - b).toNat + 1, by omega⟩ := by
  unfold Bond.bondF
  rw [dif_pos hx]
  show padL d b L (x - b).toNat 2 (singletBond 1 0 1) = _
  rw [padL_singletBond (by omega), tl_eq_singletBond]

/-- The commutator of the Temperley–Lieb bond with a diagonal vector, in a frame containing the
bond. -/
theorem adB_dvec (f : ICfg d → ℝ) {a : ℤ} {r : ℕ} {x : ℤ} (hx : a ≤ x ∧ x + 1 < a + r) :
    adB (tlB d) x (dvec f a r) =
      Setting.emb a r (tl (⟨(x - a).toNat, by omega⟩ : Fin r) ⟨(x - a).toNat + 1, by omega⟩ *
          Matrix.diagonal (fun u => ((f (ex a r u) : ℝ) : ℂ)) -
        Matrix.diagonal (fun u => ((f (ex a r u) : ℝ) : ℂ)) *
          tl (⟨(x - a).toNat, by omega⟩ : Fin r) ⟨(x - a).toNat + 1, by omega⟩) := by
  rw [adB_eq_Kb _ (dvec_mem f a r) hx]
  unfold Bond.Kb dvec
  rw [toMat_emb, bondF_tlB hx]

lemma comm_tl_diag_apply {r : ℕ} (i j : Fin r) (F : Config d r → ℂ) (w w' : Config d r) :
    (((tl i j : Op d r) * (Matrix.diagonal F : Op d r) - (Matrix.diagonal F : Op d r) * tl i j :
      Op d r)) w w' = (tl i j : Op d r) w w' * (F w' - F w) := by
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring

/-- The commutator vanishes if `F` is invariant under the moves of `e`. -/
lemma comm_tl_diag_eq_zero {r : ℕ} (i j : Fin r) {F : Config d r → ℂ}
    (hF : ∀ w w', tl i j w w' ≠ 0 → F w' = F w) :
    (tl i j : Op d r) * Matrix.diagonal F - Matrix.diagonal F * tl i j = 0 := by
  ext w w'
  rw [comm_tl_diag_apply, Matrix.zero_apply]
  by_cases h : tl i j w w' = 0
  · rw [h, zero_mul]
  · rw [hF w w' h, sub_self, mul_zero]

lemma tl_apply_cases {r : ℕ} (i j : Fin r) (w w' : Config d r) :
    (tl i j : Op d r) w w' = 0 ∨ (tl i j : Op d r) w w' = 1 := by
  rw [tl_apply]; split_ifs <;> simp

/-- The square norm of `emb [e, diag F]`: the average over `w` of `Σ_b |F(w_{ij→bb}) - F w|²`
on the configurations with `w_i = w_j`. -/
lemma norm_emb_comm_sq {a : ℤ} {r : ℕ} {i j : Fin r} (hij : i ≠ j) (F : Config d r → ℝ) :
    ‖Setting.emb a r (tl i j * Matrix.diagonal (fun u => (F u : ℂ)) -
        Matrix.diagonal (fun u => (F u : ℂ)) * tl i j)‖ ^ 2 =
      avg fun w : Config d r =>
        if w i = w j then ∑ b : Fin d, (F (setPair w i j b) - F w) ^ 2 else 0 := by
  set Y := tl i j * Matrix.diagonal (fun u => (F u : ℂ)) -
    Matrix.diagonal (fun u => (F u : ℂ)) * tl i j with hYdef
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (Setting.emb a r Y)
  rw [inner_emb] at h
  have hY : ∀ w w', Y w w' = tl i j w w' * ((F w' : ℂ) - F w) := fun w w' =>
    comm_tl_diag_apply i j _ w w'
  have hrow : ∀ w, ∑ w', star (Y w w') * Y w w' =
      ((if w i = w j then ∑ b : Fin d, (F (setPair w i j b) - F w) ^ 2 else 0 : ℝ) : ℂ) := by
    intro w
    have e1 : ∀ w', star (Y w w') * Y w w' = tl i j w w' * (((F w' - F w) ^ 2 : ℝ) : ℂ) := by
      intro w'
      rw [hY]
      rcases tl_apply_cases i j w w' with h0 | h0 <;> rw [h0]
      · simp
      · simp only [one_mul, star_sub, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    simp_rw [e1, tl_apply_eq_sum hij]
    by_cases hw : w i = w j
    · simp only [if_pos hw, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      push_cast; rfl
    · simp [hw]
  have htr : trace (Yᴴ * Y) = ∑ w, ((if w i = w j then
      ∑ b : Fin d, (F (setPair w i j b) - F w) ^ 2 else 0 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => hrow w
  rw [← h, htr, avg]
  have e3 : ((d : ℂ) ^ r)⁻¹ * ∑ w : Config d r, ((if w i = w j then
      ∑ b : Fin d, (F (setPair w i j b) - F w) ^ 2 else 0 : ℝ) : ℂ) =
      (((∑ w : Config d r, if w i = w j then
        ∑ b : Fin d, (F (setPair w i j b) - F w) ^ 2 else 0) / (d : ℝ) ^ r : ℝ) : ℂ) := by
    push_cast; rw [div_eq_inv_mul]
  rw [e3, RCLike.re_to_complex, Complex.ofReal_re]

/-- The square norm of `emb [e, diag F]` is at most `4B²d` times the probability of the
configurations where `F` is not invariant under the moves of `e`, if `|F| ≤ B`. -/
lemma norm_emb_comm_sq_le {a : ℤ} {r : ℕ} {i j : Fin r} (hij : i ≠ j) (F : Config d r → ℝ)
    (B : ℝ) (hF : ∀ w, |F w| ≤ B) (G : Config d r → Prop) [DecidablePred G]
    (hinv : ∀ w, G w → w i = w j → ∀ b, F (setPair w i j b) = F w) :
    ‖Setting.emb a r (tl i j * Matrix.diagonal (fun u => (F u : ℂ)) -
        Matrix.diagonal (fun u => (F u : ℂ)) * tl i j)‖ ^ 2 ≤
      4 * B ^ 2 * d * avg (fun w => if G w then (0 : ℝ) else 1) := by
  rw [norm_emb_comm_sq hij, ← avg_mul_left]
  refine avg_mono fun w => ?_
  by_cases hg : G w
  · rw [if_pos hg, mul_zero]
    split_ifs with h
    · simp [hinv w hg h]
    · rfl
  · rw [if_neg hg, mul_one]
    split_ifs with h
    · calc ∑ b : Fin d, (F (setPair w i j b) - F w) ^ 2 ≤ ∑ _b : Fin d, (4 * B ^ 2 : ℝ) :=
            Finset.sum_le_sum fun b _ => by
              have h1 := abs_le.1 (hF (setPair w i j b)); have h2 := abs_le.1 (hF w)
              nlinarith
        _ = 4 * B ^ 2 * d := by simp; ring
    · have := abs_nonneg (F w)
      have : 0 ≤ B := this.trans (hF w)
      positivity

end Kpz.Singlet
