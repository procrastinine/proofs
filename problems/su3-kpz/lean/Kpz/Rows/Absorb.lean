import Kpz.Rows.SymGate
import Kpz.Rows.Finite.RowK

/-!
# Absorption, localization of one row step, unitarity (prop:absorption, cor:localize-step, cor:row-unitary)

Everything is stated for one gate `G : Gate α d` (auxiliary space `ℂ^α`, sites `ℂ^d`).

* `Gate.Ul l = R_{l₀} ⋯ R_{l_k}`: the gates of the sites of the list `l`, so that
  `U_l^* Y U_l = R_{l_k}^* ⋯ R_{l_0}^* Y R_{l_0} ⋯ R_{l_k}` conjugates successively by the gates of
  the fresh sites `l = [l₀, l₁, …]`.
* `Gate.Absorbs C c L`: **prop:absorption** for the gate, with constants `C, c` and scale `L`
  (`L = L_s = (s+1)² log(2+s)` for the gate `R_s(0)`): every `Y` on `Aux ⊗ (ℂ^d)^{⊗n}` acting
  trivially on the distinct fresh sites `l` (it commutes with their matrix units) satisfies
  `‖Z - 1 ⊗ τ_A(Z)‖ ≤ C e^{-c b/L} ‖Y‖` for `Z = U_l^* Y U_l`, `b = |l|`. Norms are
  Hilbert–Schmidt norms on `Aux ⊗ (ℂ^d)^{⊗n}`; since both sides live on the same space this is
  the manuscript's normalized norm up to a common factor. For a Lax family it follows from (R5)
  (`Kpz.LaxFamily.lax_absorbs`); for the permutation family from the sector chain of
  lem:sector-chain (`absorption`, constants of `Kpz.Rows.Finite.absorbBound_form`).
* `gap_TcU`, `gap_TcA`: the finite-volume consequence used in cor:localize-step:
  `‖Y‖² - ‖𝒯_{I_b} Y‖² ≤ (C e^{-cb/L})² ‖Y‖²`.
* **cor:localize-step**, `ℋ` part: `localize_step` (`T`, `I_b = [a-b, c]`),
  `localize_step_adj` (`T^*`, `I_b = [a, c+b]`), and `EL_localize`
  (`E_{I_b} T Y = 𝒯_{I_b} Y`).  The fibre bound is in `Kpz.Rows.Fibre`.
* **cor:row-unitary**, `ℋ` part: `Trow_unitary`.  The fibre statement is in `Kpz.Rows.Fibre`.

**Departures.**  The `ℋ`-norm identity `‖T Y - E_{I_b} T Y‖² = ‖T Y‖² - ‖E_{I_b} T Y‖²` is the
Pythagoras identity for the coordinate projection `E_{I_b}` (`norm_sq_EL`).  For `T^*` the
manuscript says "the gate `R^* = -R` gives the same sector chain"; here the conjugation
`U (·) U^*` by the fresh gates is rewritten as `U_l^*(·)U_l` for the list `l = [c+1, …, c+b]`
(`Gate.Pk_conj`), using `R W R^* = R^* W R` for `R^* = -R` (the zero-rapidity gates), so the
same hypothesis applies.  Isometry on all of `ℋ` is obtained from local vectors via
`lp.hasSum_single` (finite word sums are local).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open Matrix Finset Complex Kpz.Lax Filter Topology
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Setting

variable {d : ℕ}

/-! ### prop:absorption -/

lemma Lsec_pos (t : ℕ) : 0 < Lsec t := by
  unfold Lsec
  have h : (0 : ℝ) < Real.log (2 + t) :=
    Real.log_pos (by have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith)
  positivity

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] (G : Gate α d)

/-- `U_l = R_{l₀} ⋯ R_{l_k}`, the gates of the sites of `l`. -/
def Ul {r : ℕ} (l : List (Fin r)) : Matrix (α × Cfg d r) (α × Cfg d r) ℂ := (l.map G.Rg).prod

lemma Ul_nil {r : ℕ} : G.Ul ([] : List (Fin r)) = 1 := rfl

lemma Ul_cons {r : ℕ} (j : Fin r) (l : List (Fin r)) : G.Ul (j :: l) = G.Rg j * G.Ul l := by
  simp [Ul]

lemma Ul_append {r : ℕ} (l1 l2 : List (Fin r)) : G.Ul (l1 ++ l2) = G.Ul l1 * G.Ul l2 := by
  simp [Ul, List.map_append, List.prod_append]

lemma Ul_unitary {r : ℕ} : ∀ l : List (Fin r), (G.Ul l)ᴴ * G.Ul l = 1 ∧ G.Ul l * (G.Ul l)ᴴ = 1
  | [] => by simp [Ul_nil]
  | j :: l => by
    obtain ⟨h1, h2⟩ := Ul_unitary l
    obtain ⟨g1, g2⟩ := G.Rg_unitary j
    rw [Ul_cons, conjTranspose_mul]
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G.Rg j)ᴴ, g1, Matrix.one_mul, h1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G.Ul l), h2, Matrix.one_mul, g2]

/-- **prop:absorption** for the gate `G` with constants `C, c` and scale `L`: for every `Y` on
`Aux ⊗ (ℂ^d)^{⊗n}` acting trivially on the distinct fresh sites `l`, the result
`Z = U_l^* Y U_l` of conjugating successively by their gates satisfies
`‖Z - 1 ⊗ τ_A(Z)‖ ≤ C e^{-c b/L} ‖Y‖`, `b = |l|`. -/
def Absorbs (C c L : ℝ) : Prop :=
  ∀ (n : ℕ) (l : List (Fin n)), l.Nodup →
    ∀ Y : Matrix (α × Cfg d n) (α × Cfg d n) ℂ, (∀ j ∈ l, (SU α j).Comm Y) →
      hn ((G.Ul l)ᴴ * Y * G.Ul l - siteHom α (Cfg d n) (ptrA ((G.Ul l)ᴴ * Y * G.Ul l)))
        ≤ C * Real.exp (-(c * l.length / L)) * hn Y

lemma Absorbs.mono {G : Gate α d} {C c L c' L' : ℝ} (h : G.Absorbs C c L) (hC : 0 ≤ C)
    (hle : ∀ b : ℕ, c' * b / L' ≤ c * b / L) : G.Absorbs C c' L' := by
  intro n l hl Y hY
  refine (h n l hl Y hY).trans ?_
  have := hle l.length
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
    hC) (hn_nonneg _)

end Gate

/-- A family of gates `G t`, `t ∈ ℕ`, on the auxiliary spaces `ℂ^{α t}` (only `t ≥ 1` is used):
the zero-rapidity gates `R_t(0)` of the permutation family (`symFam`) or of a Lax family
(`Kpz.LaxFamily.laxFam`). -/
structure GateFam (d : ℕ) where
  /-- The auxiliary index types. -/
  α : ℕ → Type
  [fin : ∀ t, Fintype (α t)]
  [dec : ∀ t, DecidableEq (α t)]
  [ne : ∀ t, Nonempty (α t)]
  /-- The gates. -/
  G : ∀ t, Gate (α t) d

attribute [instance] GateFam.fin GateFam.dec GateFam.ne

namespace GateFam

variable (Fm : GateFam d)

/-- **prop:absorption** for the family: every gate `G t`, `t ≥ 1`, absorbs with constants
`C, c` and scale `L_t`. -/
def Absorbs (C c : ℝ) : Prop := ∀ t : ℕ, 1 ≤ t → (Fm.G t).Absorbs C c (Lsec t)

/-- The gates are skew-Hermitian, `G_t^* = -G_t` (zero rapidity). -/
def Skew : Prop := ∀ t : ℕ, 1 ≤ t → (Fm.G t).Rᴴ = -(Fm.G t).R

end GateFam

variable [NeZero d]

lemma symGate_Ul {s r : ℕ} : ∀ l : List (Fin r), (symGate (d := d) s 0).Ul l = (Fc d s r).Ul l
  | [] => rfl
  | j :: l => by
    rw [Gate.Ul_cons, Frame.Ul_cons, symGate_Ul l, Rg_eq_Rop]; rfl

/-- `R_t(0)^* = -R_t(0)`. -/
lemma symGate_R_star (t : ℕ) : (symGate (d := d) t 0).Rᴴ = -(symGate t 0).R := by
  rw [← star_eq_conjTranspose]; exact star_R0 L1_star U1_star L1_comm

variable (d) in
/-- The permutation family: `G_t = R_t(0)` with auxiliary space `Sym^t ℂ^d`. -/
def symFam : GateFam d where
  α t := SymIdx d t
  G t := symGate t 0

lemma symFam_G (t : ℕ) : (symFam d).G t = symGate t 0 := rfl

lemma symFam_skew : (symFam d).Skew := fun t _ => symGate_R_star t

/-- **prop:absorption** for the permutation family: for `d ≥ 2` there are `C_d, c_d > 0` such
that every gate `R_t(0)`, `t ≥ 1`, absorbs with constants `C_d, c_d` and scale `L_t`
(`C = √2`, `c = log 2/(2 C_d)`, from the sector chain of lem:sector-chain,
`Kpz.Rows.Finite.absorbBound_form`). -/
theorem absorption (hd : 2 ≤ d) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ (symFam d).Absorbs C c :=
  ⟨Real.sqrt 2, Real.log 2 / (2 * Kpz.Rows.Finite.Cab d), Real.sqrt_pos.mpr (by norm_num),
    div_pos (Real.log_pos (by norm_num)) (by have := Kpz.Rows.Finite.Cab_pos (d := d); positivity),
    fun t ht => by
      change (symGate (d := d) t 0).Absorbs _ _ _
      intro n l hl Y hY
      rw [symGate_Ul]
      exact Kpz.Rows.Finite.absorbBound_form hd t n ht l hl Y hY⟩

section Generic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

/-- The finite-volume gap from a bound on the auxiliary-traceless part. -/
lemma gap_le {n : ℕ} {Y : Matrix (Cfg d n) (Cfg d n) ℂ} {Z : Matrix (α × Cfg d n) (α × Cfg d n) ℂ}
    (hZ : hn Z = hn (siteHom α (Cfg d n) Y)) {K : ℝ}
    (hK : hn (Z - siteHom α (Cfg d n) (ptrA Z)) ≤ K * hn (siteHom α (Cfg d n) Y)) :
    nrmA Y ^ 2 - nrmA (ptrA Z) ^ 2 ≤ K ^ 2 * nrmA Y ^ 2 := by
  have hP := hn_sq_pyth Z
  rw [hZ, hn_siteHom, hn_siteHom] at hP
  rw [hn_siteHom] at hK
  have hA : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hsA := Real.sq_sqrt hA.le
  have h2 := pow_le_pow_left₀ (hn_nonneg _) hK 2
  have hmain : hn Y ^ 2 - hn (ptrA Z) ^ 2 ≤ K ^ 2 * hn Y ^ 2 := by
    have e : (Fintype.card α : ℝ) * (hn Y ^ 2 - hn (ptrA Z) ^ 2)
        ≤ (Fintype.card α : ℝ) * (K ^ 2 * hn Y ^ 2) := by
      rw [mul_pow, mul_pow, hsA] at hP
      rw [mul_pow, mul_pow, hsA] at h2
      nlinarith
    exact le_of_mul_le_mul_left e hA
  have hD : (0 : ℝ) < (d : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))) n
  rw [nrmA_eq, nrmA_eq, div_pow, div_pow, Real.sq_sqrt hD.le, ← sub_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hmain hD.le

/-! ### Splitting the gate product -/

/-- The sites `k-1, …, 0` (as a list, largest first). -/
def lk (n : ℕ) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 => if h : k < n then ⟨k, h⟩ :: lk n k else lk n k

lemma lk_lt {n : ℕ} : ∀ k, ∀ j ∈ lk n k, (j : ℕ) < k
  | 0, j, hj => by simp [lk] at hj
  | k + 1, j, hj => by
    unfold lk at hj
    split_ifs at hj with h
    · rcases List.mem_cons.1 hj with e | e
      · subst e; simp
      · have := lk_lt k j e; omega
    · have := lk_lt k j hj; omega
lemma lk_nodup {n : ℕ} : ∀ k, (lk n k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    unfold lk
    split_ifs with h
    · exact List.nodup_cons.2 ⟨fun hm => by have := lk_lt k _ hm; simp at this, lk_nodup k⟩
    · exact lk_nodup k

lemma lk_length {n : ℕ} : ∀ k, k ≤ n → (lk n k).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    unfold lk; rw [dif_pos (by omega), List.length_cons, lk_length k (by omega)]

/-- The sites `b, b+1, …, b+m-1` (as a list, smallest first). -/
def lr (n b : ℕ) : ℕ → List (Fin n)
  | 0 => []
  | m + 1 => if h : b + m < n then lr n b m ++ [⟨b + m, h⟩] else lr n b m

lemma lr_mem {n b : ℕ} : ∀ m, ∀ j ∈ lr n b m, b ≤ (j : ℕ) ∧ (j : ℕ) < b + m
  | 0, j, hj => by simp [lr] at hj
  | m + 1, j, hj => by
    unfold lr at hj
    split_ifs at hj with h
    · rcases List.mem_append.1 hj with e | e
      · have := lr_mem m j e; omega
      · simp at e; subst e; simp
    · have := lr_mem m j hj; omega

lemma lr_nodup {n b : ℕ} : ∀ m, (lr n b m).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    unfold lr
    split_ifs with h
    · refine List.Nodup.append (lr_nodup m) (List.nodup_singleton _) ?_
      intro x hx hy
      simp only [List.mem_singleton] at hy; subst hy
      have := lr_mem m _ hx; simp at this
    · exact lr_nodup m

lemma lr_length {n b : ℕ} : ∀ m, b + m ≤ n → (lr n b m).length = m
  | 0, _ => rfl
  | m + 1, hm => by
    unfold lr; rw [dif_pos (by omega), List.length_append, lr_length m (by omega)]; rfl

namespace Gate

variable (G : Gate α d) {r : ℕ}

/-- `R_{b+m-1} ⋯ R_b` (sites `b ≤ j < b+m`, larger sites to the left). -/
def Pk (b : ℕ) : ℕ → Matrix (α × Cfg d r) (α × Cfg d r) ℂ
  | 0 => 1
  | m + 1 => (if h : b + m < r then G.Rg ⟨b + m, h⟩ else 1) * Pk b m

lemma Uk_add (b : ℕ) : ∀ m, G.Uk (b + m) = G.Pk b m * G.Uk (r := r) b
  | 0 => by simp [Pk]
  | m + 1 => by
    rw [← add_assoc, Pk]
    by_cases h : b + m < r
    · rw [G.Uk_succ h, dif_pos h, Uk_add b m, Matrix.mul_assoc]
    · rw [dif_neg h, Matrix.one_mul, ← Uk_add b m]
      show (if h : b + m < r then _ else _) = _
      rw [dif_neg h]

lemma Uk_eq_Ul : ∀ k, G.Uk k = G.Ul (lk r k)
  | 0 => by simp [Uk, lk, Ul]
  | k + 1 => by
    by_cases h : k < r
    · rw [G.Uk_succ h, Uk_eq_Ul k]
      show _ = G.Ul (if h : k < r then ⟨k, h⟩ :: lk r k else lk r k)
      rw [dif_pos h, Ul_cons]
    · show (if h : k < r then _ else _) = G.Ul (if h : k < r then ⟨k, h⟩ :: lk r k else lk r k)
      rw [dif_neg h, dif_neg h, Uk_eq_Ul k]

/-- `R W R^* = R^* W R` when `R^* = -R`. -/
lemma Rg_conj_swap (hR : G.Rᴴ = -G.R) (j : Fin r) (W : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) :
    G.Rg j * W * (G.Rg j)ᴴ = (G.Rg j)ᴴ * W * G.Rg j := by
  have h : (G.Rg j)ᴴ = -G.Rg j := by
    unfold Rg; rw [← thA_conjTranspose, hR, map_neg]
  rw [h]; simp

/-- `P W P^* = U_l^* W U_l` for `P = R_{b+m-1} ⋯ R_b` and `l = [b, …, b+m-1]`, when `R^* = -R`. -/
lemma Pk_conj (hR : G.Rᴴ = -G.R) (b : ℕ) : ∀ m (X : Matrix (α × Cfg d r) (α × Cfg d r) ℂ),
    G.Pk b m * X * (G.Pk b m)ᴴ = (G.Ul (lr r b m))ᴴ * X * G.Ul (lr r b m)
  | 0, X => by simp [Pk, lr, Ul]
  | m + 1, X => by
    rw [Pk, lr]
    by_cases h : b + m < r
    · rw [dif_pos h, dif_pos h, Ul_append, conjTranspose_mul, conjTranspose_mul]
      have e1 : G.Ul [⟨b + m, h⟩] = G.Rg ⟨b + m, h⟩ := by simp [Ul]
      rw [e1]
      have e2 := Pk_conj hR b m X
      calc G.Rg ⟨b + m, h⟩ * G.Pk b m * X * ((G.Pk b m)ᴴ * (G.Rg ⟨b + m, h⟩)ᴴ)
          = G.Rg ⟨b + m, h⟩ * (G.Pk b m * X * (G.Pk b m)ᴴ) * (G.Rg ⟨b + m, h⟩)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [e2, G.Rg_conj_swap hR]; simp only [Matrix.mul_assoc]
    · rw [dif_neg h, dif_neg h, Matrix.one_mul, Pk_conj hR b m X]

omit [Nonempty α] in
/-- The gate of site `i` and its adjoint act trivially on every other site `j`. -/
lemma comm_Rg_of_ne {i j : Fin r} (h : j ≠ i) :
    (SU α j).Comm (G.Rg i) ∧ (SU α j).Comm (G.Rg i)ᴴ := by
  have hY : ∀ a b : Fin d, ∀ a' b' : Fin d,
      loc j (eu a b) * loc i (eu a' b') = loc i (eu a' b') * loc j (eu a b) :=
    fun a b a' b' => loc_comm h _ _
  exact ⟨SU_comm_of fun a b => (G.commute_siteHom_Rg (hY a b)).1,
    SU_comm_of fun a b => (G.commute_siteHom_Rg (hY a b)).2⟩

omit [Nonempty α] in
/-- The gates of sites other than `j` act trivially on site `j`. -/
lemma comm_Ul_of_ne {j : Fin r} :
    ∀ l : List (Fin r), (∀ i ∈ l, i ≠ j) → (SU α j).Comm (G.Ul l) ∧ (SU α j).Comm (G.Ul l)ᴴ
  | [], _ => by simp only [Ul_nil, conjTranspose_one]; exact ⟨MU.comm_one _, MU.comm_one _⟩
  | i :: l, h => by
    obtain ⟨h1, h2⟩ := comm_Ul_of_ne l fun i' hi' => h i' (List.mem_cons_of_mem _ hi')
    have hi := G.comm_Rg_of_ne (Ne.symm (h i List.mem_cons_self))
    rw [Ul_cons, conjTranspose_mul]
    exact ⟨(SU α j).comm_mul hi.1 h1, (SU α j).comm_mul h2 hi.2⟩

omit [Nonempty α] in
lemma comm_Pk (b : ℕ) {j : Fin r} (hj : (j : ℕ) < b) : ∀ m,
    (SU α j).Comm (G.Pk b m) ∧ (SU α j).Comm (G.Pk b m)ᴴ
  | 0 => by simp only [Pk, conjTranspose_one]; exact ⟨(MU.comm_one _), (MU.comm_one _)⟩
  | m + 1 => by
    obtain ⟨ih1, ih2⟩ := comm_Pk b hj m
    rw [Pk, conjTranspose_mul]
    by_cases h : b + m < r
    · rw [dif_pos h]
      have hne : j ≠ ⟨b + m, h⟩ := fun e => by rw [e] at hj; simp at hj
      exact ⟨(SU α j).comm_mul (G.comm_Rg_of_ne hne).1 ih1,
        (SU α j).comm_mul ih2 (G.comm_Rg_of_ne hne).2⟩
    · rw [dif_neg h, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; exact ⟨ih1, ih2⟩

omit [Nonempty α] in
lemma comm_Uk_right {j : Fin r} : ∀ k, k ≤ (j : ℕ) →
    (SU α j).Comm (G.Uk k) ∧ (SU α j).Comm (G.Uk k)ᴴ
  | 0, _ => by simp only [Uk, conjTranspose_one]; exact ⟨(MU.comm_one _), (MU.comm_one _)⟩
  | k + 1, hk => by
    obtain ⟨ih1, ih2⟩ := comm_Uk_right (j := j) k (by omega)
    by_cases h : k < r
    · rw [G.Uk_succ h, conjTranspose_mul]
      have hne : j ≠ ⟨k, h⟩ := fun e => by rw [e] at hk; simp at hk
      exact ⟨(SU α j).comm_mul (G.comm_Rg_of_ne hne).1 ih1,
        (SU α j).comm_mul ih2 (G.comm_Rg_of_ne hne).2⟩
    · show (SU α j).Comm (if h : k < r then _ else _) ∧ (SU α j).Comm (if h : k < r then _ else _)ᴴ
      rw [dif_neg h]; exact ⟨ih1, ih2⟩

end Gate

lemma comm_siteHom_of {r : ℕ} {j : Fin r} {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (hY : (siteMU j).Comm Y) : (SU α j).Comm (siteHom α (Cfg d r) Y) := fun a b => by
  show siteHom _ _ Y * siteHom _ _ (loc j (eu a b)) = siteHom _ _ (loc j (eu a b)) * siteHom _ _ Y
  have h : Y * loc j (eu a b) = loc j (eu a b) * Y := hY a b
  rw [← map_mul, ← map_mul, h]

/-! ### The finite-volume gaps -/

namespace Gate

variable (G : Gate α d)

/-- Fresh sites on the left: `‖Y‖² - ‖𝒯_{[0,n)} Y‖² ≤ (C e^{-cb/L})² ‖Y‖²` when `Y` acts
trivially on the sites `0, …, b-1`. -/
theorem gap_TcU {C c L : ℝ} (hA : G.Absorbs C c L) {n b : ℕ} (hb : b ≤ n)
    (Y : Matrix (Cfg d n) (Cfg d n) ℂ) (hY : ∀ j : Fin n, (j : ℕ) < b → (siteMU j).Comm Y) :
    nrmA Y ^ 2 - nrmA (G.TcU Y) ^ 2 ≤ (C * Real.exp (-(c * b / L))) ^ 2 * nrmA Y ^ 2 := by
  set X := siteHom α (Cfg d n) Y
  set P := G.Pk b (n - b) (r := n)
  have hU : G.Ug = P * G.Uk b := by
    rw [← G.Uk_eq_Ug, ← G.Uk_add, Nat.add_sub_cancel' hb]
  set Y' := Pᴴ * X * P
  have hZ : (G.Ug)ᴴ * X * G.Ug = (G.Uk b)ᴴ * Y' * G.Uk b := by
    rw [hU, conjTranspose_mul]; simp only [Y', Matrix.mul_assoc]
  have hcomm : ∀ j ∈ lk n b, (SU α j).Comm Y' := fun j hj => by
    have hjb := lk_lt b j hj
    exact (SU α j).comm_mul ((SU α j).comm_mul (G.comm_Pk b hjb _).2
      (comm_siteHom_of (hY j hjb))) (G.comm_Pk b hjb _).1
  have hB := hA n (lk n b) (lk_nodup b) Y' hcomm
  rw [← G.Uk_eq_Ul, ← hZ, lk_length b hb] at hB
  have hnY' : hn Y' = hn X := by
    rw [← G.hn_conj_Ug X, hZ, hn_mul_unitary_right (G.Uk_unitary b).2,
      hn_mul_unitary_left (G.Uk_unitary b).2]
  rw [hnY'] at hB
  exact gap_le (G.hn_conj_Ug X) hB

/-- Fresh sites on the right: `‖Y‖² - ‖τ_A(U(1⊗Y)U^*)‖² ≤ (C e^{-c(n-r)/L})² ‖Y‖²` when `Y`
acts trivially on the sites `r, …, n-1` (for a gate with `R^* = -R`). -/
theorem gap_TcA {C c L : ℝ} (hA : G.Absorbs C c L) (hR : G.Rᴴ = -G.R) {n r : ℕ} (hr : r ≤ n)
    (Y : Matrix (Cfg d n) (Cfg d n) ℂ) (hY : ∀ j : Fin n, r ≤ (j : ℕ) → (siteMU j).Comm Y) :
    nrmA Y ^ 2 - nrmA (G.TcA Y) ^ 2
      ≤ (C * Real.exp (-(c * ((n - r : ℕ) : ℝ) / L))) ^ 2 * nrmA Y ^ 2 := by
  set X := siteHom α (Cfg d n) Y
  have hU : G.Ug = G.Pk r (n - r) (r := n) * G.Uk r := by
    rw [← G.Uk_eq_Ug, ← G.Uk_add, Nat.add_sub_cancel' hr]
  set Y' := G.Uk r * X * (G.Uk r)ᴴ
  have hZ : G.Ug * X * (G.Ug)ᴴ = (G.Ul (lr n r (n - r)))ᴴ * Y' * G.Ul (lr n r (n - r)) := by
    rw [← G.Pk_conj hR r (n - r) Y', hU, conjTranspose_mul]; simp only [Y', Matrix.mul_assoc]
  have hcomm : ∀ j ∈ lr n r (n - r), (SU α j).Comm Y' := fun j hj => by
    have hjr := (lr_mem _ j hj).1
    exact (SU α j).comm_mul ((SU α j).comm_mul (G.comm_Uk_right r hjr).1
      (comm_siteHom_of (hY j hjr))) (G.comm_Uk_right r hjr).2
  have hB := hA n (lr n r (n - r)) (lr_nodup _) Y' hcomm
  rw [← hZ, lr_length _ (by omega)] at hB
  have hnY' : hn Y' = hn X := by
    have h1 : (G.Uk (r := n) r)ᴴ * (G.Uk r)ᴴᴴ = 1 := by
      rw [conjTranspose_conjTranspose]; exact (G.Uk_unitary r).1
    show hn (G.Uk r * X * (G.Uk r)ᴴ) = hn X
    rw [hn_mul_unitary_right h1]
    conv_lhs => rw [← conjTranspose_conjTranspose (G.Uk (r := n) r)]
    rw [hn_mul_unitary_left h1]
  rw [hnY'] at hB
  exact gap_le (G.hn_conj_Ug' X) hB

end Gate

end Generic

/-! ### `ℋ`-level localization -/

lemma norm_EL_le (Λ : Set ℤ) (v : Hs d) : ‖EL Λ v‖ ≤ ‖v‖ := by
  have h := norm_sq_EL Λ v
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg ‖v - EL Λ v‖])
/-- `toMat a n x` acts trivially on site `j` when `x ∈ ℋ_Λ` and `a + j ∉ Λ`. -/
lemma comm_toMat_of_mem {Λ : Set ℤ} {x : Hs d} (hx : x ∈ HL Λ) {a : ℤ} {n : ℕ} {j : Fin n}
    (hj : a + j ∉ Λ) : (siteMU j).Comm (toMat a n x) := by
  have h1 : EL {y | y ≠ a + j} (emb a n (toMat a n x)) = emb a n (toMat a n x) := by
    apply EL_of_mem
    rw [emb_toMat]
    intro w hw
    by_cases hw' : SuppIn (Iv a n) w
    · rw [EL, cproj_apply_pos _ hw']
      refine hx w fun hΛ => hw fun y hy => ?_
      simp only [Set.mem_setOf_eq]
      intro e; exact hj (e ▸ hΛ hy)
    · rw [EL, cproj_apply_neg _ hw']
  have h2 : (siteMU j).ptr (toMat a n x) = toMat a n x := by
    have e := emb_ptr a j (toMat a n x)
    rw [h1] at e
    have := congrArg (toMat a n) e
    rwa [toMat_emb, toMat_emb] at this
  rw [← h2]; exact (siteMU j).comm_ptr _

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (G : Gate α d)

lemma norm_TrowA_apply_le (v : Hs d) : ‖G.TrowA v‖ ≤ ‖v‖ := by
  have h1 : ‖G.TrowA‖ ≤ 1 := by
    unfold TrowA; rw [LinearIsometryEquiv.norm_map]; exact G.norm_Trow_le
  have h := (G.TrowA).le_opNorm v
  exact h.trans (by nlinarith [norm_nonneg v])

/-- `E_{I_b} T Y = 𝒯_{I_b} Y` for `Y ∈ Alg_{[a,c]}`, `I_b = [a-b, c]` (cor:localize-step). -/
theorem EL_localize (a : ℤ) (r b : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    EL (Iv (a - b) (b + r)) (G.Trow (emb a r Y))
      = emb (a - b) (b + r) (G.TcU (toMat (a - b) (b + r) (emb a r Y))) := by
  refine G.EL_Trow (HL_mono ?_ (emb_mem a Y))
  intro y hy; simp only [Iv, Set.mem_setOf_eq, Set.mem_Iic] at hy ⊢; push_cast; omega

/-- The gap `‖Y‖² - ‖E_{I_b} T Y‖² ≤ (C e^{-cb/L})² ‖Y‖²` (proof of cor:localize-step). -/
theorem gap_Trow {C c L : ℝ} (hA : G.Absorbs C c L) (a : ℤ) (r b : ℕ)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ‖emb a r Y‖ ^ 2 - ‖EL (Iv (a - b) (b + r)) (G.Trow (emb a r Y))‖ ^ 2
      ≤ (C * Real.exp (-(c * b / L))) ^ 2 * ‖emb a r Y‖ ^ 2 := by
  have hxI : emb a r Y ∈ HL (Iv (a - b) (b + r)) := HL_mono (fun y hy => by
    simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast; omega) (emb_mem a Y)
  have hnx : ‖emb a r Y‖ = nrmA (toMat (a - b) (b + r) (emb a r Y)) := by
    conv_lhs => rw [← emb_eq_of_mem hxI]
    exact norm_emb _ _
  rw [G.EL_localize, hnx, norm_emb]
  refine G.gap_TcU hA (by omega) _ fun j hj => comm_toMat_of_mem (emb_mem a Y) ?_
  simp only [Iv, Set.mem_setOf_eq]; omega

/-- The gap for `T^*`, `I_b = [a, c+b]`. -/
theorem gap_TrowA {C c L : ℝ} (hA : G.Absorbs C c L) (hR : G.Rᴴ = -G.R) (a : ℤ) (r b : ℕ)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ‖emb a r Y‖ ^ 2 - ‖EL (Iv a (r + b)) (G.TrowA (emb a r Y))‖ ^ 2
      ≤ (C * Real.exp (-(c * b / L))) ^ 2 * ‖emb a r Y‖ ^ 2 := by
  have hxI : emb a r Y ∈ HL (Iv a (r + b)) := HL_mono (fun y hy => by
    simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast; omega) (emb_mem a Y)
  have hnx : ‖emb a r Y‖ = nrmA (toMat a (r + b) (emb a r Y)) := by
    conv_lhs => rw [← emb_eq_of_mem hxI]
    exact norm_emb _ _
  rw [G.EL_TrowA (HL_mono (Iv_subset_Ici a (r + b)) hxI), hnx, norm_emb]
  have h := G.gap_TcA hA hR (n := r + b) (r := r) (by omega) (toMat a (r + b) (emb a r Y))
    fun j hj => comm_toMat_of_mem (emb_mem a Y) (by simp only [Iv, Set.mem_setOf_eq]; omega)
  rwa [show r + b - r = b by omega] at h

/-- **cor:localize-step**, `ℋ` part, for `T`: for `Y ∈ Alg_{[a,c]}` and
`I_b = [a-b, c]`, `‖T Y - E_{I_b} T Y‖ ≤ C e^{-cb/L} ‖Y‖`. -/
theorem localize_step {C c L : ℝ} (hA : G.Absorbs C c L) (hC : 0 ≤ C)
    (a : ℤ) (r b : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ‖G.Trow (emb a r Y) - EL (Iv (a - b) (b + r)) (G.Trow (emb a r Y))‖
      ≤ C * Real.exp (-(c * b / L)) * ‖emb a r Y‖ := by
  have h1 := norm_sq_EL (Iv (a - b) (b + r)) (G.Trow (emb a r Y))
  have h2 := G.norm_Trow_apply_le (emb a r Y)
  have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h3 := G.gap_Trow hA a r b Y
  have hK : 0 ≤ C * Real.exp (-(c * b / L)) := mul_nonneg hC (Real.exp_pos _).le
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow]
  linarith

/-- **cor:localize-step**, `ℋ` part, for `T^*`: `I_b = [a, c+b]`. -/
theorem localize_step_adj {C c L : ℝ} (hA : G.Absorbs C c L) (hR : G.Rᴴ = -G.R) (hC : 0 ≤ C)
    (a : ℤ) (r b : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ‖G.TrowA (emb a r Y) - EL (Iv a (r + b)) (G.TrowA (emb a r Y))‖
      ≤ C * Real.exp (-(c * b / L)) * ‖emb a r Y‖ := by
  have h1 := norm_sq_EL (Iv a (r + b)) (G.TrowA (emb a r Y))
  have h2 := G.norm_TrowA_apply_le (emb a r Y)
  have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h3 := G.gap_TrowA hA hR a r b Y
  have hK : 0 ≤ C * Real.exp (-(c * b / L)) := mul_nonneg hC (Real.exp_pos _).le
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow]
  linarith

end Gate

/-! ### Unitarity at zero rapidity -/

lemma tendsto_gap {C c L : ℝ} (hc : 0 < c) (hL : 0 < L) (x : ℝ) :
    Tendsto (fun b : ℕ => (C * Real.exp (-(c * b / L))) ^ 2 * x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℕ => c * (b : ℝ) / L) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).atTop_div_const hL
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 := ((h2.const_mul C).pow 2).mul_const x
  simpa using h3

lemma norm_ge_of_gap {x y : ℝ} (hy : 0 ≤ y) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ b, x ^ 2 - y ^ 2 ≤ f b) (hx : 0 ≤ x) : x ≤ y := by
  have := ge_of_tendsto' hf h
  exact (pow_le_pow_iff_left₀ hx hy two_ne_zero).1 (by linarith)

/-- A bounded operator that preserves the norm of every local vector is an isometry
(local vectors are dense: `lp.hasSum_single`). -/
theorem norm_eq_of_local (T : Hs d →L[ℂ] Hs d)
    (h : ∀ (a : ℤ) (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ), ‖T (emb a r Y)‖ = ‖emb a r Y‖)
    (v : Hs d) : ‖T v‖ = ‖v‖ := by
  have hS : IsClosed {v : Hs d | ‖T v‖ = ‖v‖} :=
    isClosed_eq (continuous_norm.comp T.continuous) continuous_norm
  have hsum := lp.hasSum_single (E := fun _ : Word d => ℂ) (p := 2) (by norm_num : (2 : ENNReal) ≠ ⊤) v
  refine hS.mem_of_tendsto hsum (Eventually.of_forall fun F => ?_)
  set N := F.sup Setting.bd
  have hmem : ∑ w ∈ F, lp.single 2 w (v w) ∈ HL (Iv (-(N : ℤ)) (2 * N + 1)) :=
    Submodule.sum_mem _ fun w hw => single_mem_HL (fun x hx => by
      have h1 := natAbs_le_bd (Finset.mem_coe.1 hx)
      have h2 : Setting.bd w ≤ N := Finset.le_sup hw
      simp only [Iv, Set.mem_setOf_eq]; push_cast; omega) _
  show ‖T _‖ = ‖_‖
  rw [← emb_eq_of_mem hmem]
  exact h _ _ _

namespace Gate

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (G : Gate α d)

theorem norm_Trow_emb {C c L : ℝ} (hA : G.Absorbs C c L) (hc : 0 < c) (hL : 0 < L)
    (a : ℤ) (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ‖G.Trow (emb a r Y)‖ = ‖emb a r Y‖ := by
  refine le_antisymm (G.norm_Trow_apply_le _) (norm_ge_of_gap (norm_nonneg _)
    (tendsto_gap (C := C) hc hL (‖emb a r Y‖ ^ 2)) (fun b => ?_) (norm_nonneg _))
  have h3 := G.gap_Trow hA a r b Y
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_EL_le (Iv (a - b) (b + r))
    (G.Trow (emb a r Y))) 2
  linarith

theorem norm_TrowA_emb {C c L : ℝ} (hA : G.Absorbs C c L) (hR : G.Rᴴ = -G.R) (hc : 0 < c)
    (hL : 0 < L) (a : ℤ) (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    ‖G.TrowA (emb a r Y)‖ = ‖emb a r Y‖ := by
  refine le_antisymm (G.norm_TrowA_apply_le _) (norm_ge_of_gap (norm_nonneg _)
    (tendsto_gap (C := C) hc hL (‖emb a r Y‖ ^ 2)) (fun b => ?_) (norm_nonneg _))
  have h3 := G.gap_TrowA hA hR a r b Y
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_EL_le (Iv a (r + b))
    (G.TrowA (emb a r Y))) 2
  linarith

/-- `T` and `T^*` are isometries under prop:absorption (cor:row-unitary). -/
theorem Trow_isometry {C c L : ℝ} (hA : G.Absorbs C c L) (hR : G.Rᴴ = -G.R) (hc : 0 < c)
    (hL : 0 < L) (v : Hs d) : ‖G.Trow v‖ = ‖v‖ ∧ ‖G.TrowA v‖ = ‖v‖ :=
  ⟨norm_eq_of_local _ (G.norm_Trow_emb hA hc hL) v,
    norm_eq_of_local _ (G.norm_TrowA_emb hA hR hc hL) v⟩

/-- **cor:row-unitary**, `ℋ` part: under prop:absorption the row of a gate with `R^* = -R`
(the zero-rapidity gates) is unitary on `ℋ`. -/
theorem Trow_unitary {C c L : ℝ} (hA : G.Absorbs C c L) (hR : G.Rᴴ = -G.R) (hc : 0 < c)
    (hL : 0 < L) : G.Trow ∈ unitary (Hs d →L[ℂ] Hs d) := by
  have h1 : ∀ v, ‖G.Trow v‖ = ‖v‖ := fun v => (G.Trow_isometry hA hR hc hL v).1
  have h2 : ∀ v, ‖G.TrowA v‖ = ‖v‖ := fun v => (G.Trow_isometry hA hR hc hL v).2
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint]
  refine ⟨(ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 h1, ?_⟩
  have := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 h2
  rwa [TrowA, ContinuousLinearMap.adjoint_adjoint] at this

end Gate

end Kpz.Rows
