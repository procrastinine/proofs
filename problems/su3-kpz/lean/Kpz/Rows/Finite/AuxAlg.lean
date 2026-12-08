import Kpz.Lax.Degree

/-!
# Identities in a `gl(d)` relation algebra for lem:degree and lem:sector-chain

For `L : GlRel A d s` (generators `G_ab`), write `J_ab Y = [G_ab, Y]` (`adg`), `S_ab Y = {G_ab, Y}`
(`acg`) and `K_ab Y = Σ_x (G_xa [G_bx, Y] - [G_xa, Y] G_bx)` (`Kg`); `K_ab` is the coefficient of
the site letter `e_ab` in `[X,[X, Y ⊗ 1]]` (proof of lem:sector-chain).

* `Kg_law`, `acg_law` — the families `K_ab` and `S_ba` transform like `e_ab` under conjugation:
  `F_ab ∘ J_ce = J_ce ∘ F_ab + δ_ac F_eb - δ_be F_ac`.
* `cas_adg` — the Casimir `𝒞` commutes with every `J_ce`.
* `two_Kg` and `cas_acg` — `2 K_ab = ([𝒞, S_ba] - d S_ba + 2 s δ_ab) + (terms J J)`; this is the
  `e_ab`-basis form of `[𝒞, S^c] = d S^c + 2i Σ f_bac S^b J^a` (proof of lem:sector-chain).
* `hw_*` — `G_1d^m` is a highest weight vector of weight `m(ε_1 - ε_d)` and `𝒞 G_1d^m = c_m G_1d^m`
  with `c_m = m(m+d-1)` (proof of lem:degree).
-/

noncomputable section

open Finset Kpz.Lax

namespace Kpz.Rows.Finite

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s : ℕ} (L : GlRel A d s)

/-- `J_ab Y = [G_ab, Y]`. -/
def adg (a b : Fin d) (y : A) : A := L.g a b * y - y * L.g a b

/-- `S_ab Y = {G_ab, Y}`. -/
def acg (a b : Fin d) (y : A) : A := L.g a b * y + y * L.g a b

/-- `P_ab Y = Σ_x G_xa [G_bx, Y]`. -/
def Pg (a b : Fin d) (y : A) : A := ∑ x, L.g x a * adg L b x y

/-- `Q_ab Y = Σ_x [G_xa, Y] G_bx`. -/
def Qg (a b : Fin d) (y : A) : A := ∑ x, adg L x a y * L.g b x

/-- The gate kernel `K_ab = P_ab - Q_ab`. -/
def Kg (a b : Fin d) (y : A) : A := Pg L a b y - Qg L a b y

/-- `Kg` agrees with its defining sum. -/
lemma Kg_eq (a b : Fin d) (y : A) :
    Kg L a b y = ∑ x, (L.g x a * adg L b x y - adg L x a y * L.g b x) := by
  unfold Kg Pg Qg; rw [sum_sub_distrib]

/-- The commutator. -/
def cm (h k : A) : A := h * k - k * h

omit [Algebra ℂ A] in
lemma cm_sub_left (h h' k : A) : cm (h - h') k = cm h k - cm h' k := by unfold cm; noncomm_ring

omit [Algebra ℂ A] in
lemma cm_add_left (h h' k : A) : cm (h + h') k = cm h k + cm h' k := by unfold cm; noncomm_ring

omit [Algebra ℂ A] in
lemma cm_zero_left (k : A) : cm 0 k = 0 := by unfold cm; simp

omit [Algebra ℂ A] in
lemma cm_ite_left (p : Prop) [Decidable p] (h k : A) :
    cm (if p then h else 0) k = if p then cm h k else 0 := by
  split_ifs <;> simp [cm_zero_left]

lemma adg_eq_cm (a b : Fin d) (y : A) : adg L a b y = cm (L.g a b) y := rfl

lemma gcomm (a b c e : Fin d) :
    cm (L.g a b) (L.g c e) = (if b = c then L.g a e else 0) - (if e = a then L.g c b else 0) :=
  L.comm a b c e

omit [Algebra ℂ A] in
lemma cm_mul_cm (h k m y : A) :
    cm h (k * cm m y) = k * cm m (cm h y) + cm h k * cm m y + k * cm (cm h m) y := by
  unfold cm; noncomm_ring

omit [Algebra ℂ A] in
lemma cm_cm_mul (h k m y : A) :
    cm h (cm k y * m) = cm k (cm h y) * m + cm (cm h k) y * m + cm k y * cm h m := by
  unfold cm; noncomm_ring

omit [Algebra ℂ A] in
lemma cm_sum (h : A) {ι : Type*} (t : Finset ι) (f : ι → A) :
    cm h (∑ i ∈ t, f i) = ∑ i ∈ t, cm h (f i) := by
  unfold cm; rw [mul_sum, sum_mul, ← sum_sub_distrib]

/-! ### The transformation laws -/

lemma Pg_law (a b c e : Fin d) (y : A) :
    cm (L.g c e) (Pg L a b y) = Pg L a b (cm (L.g c e) y)
      - (if a = c then Pg L e b y else 0) + (if e = b then Pg L a c y else 0) := by
  unfold Pg
  simp only [adg_eq_cm]
  rw [cm_sum]
  simp_rw [cm_mul_cm, gcomm, cm_sub_left, cm_ite_left]
  simp only [sum_add_distrib, sub_mul, mul_sub, ite_mul, zero_mul, mul_ite, mul_zero,
    sum_sub_distrib]
  by_cases hac : a = c <;> by_cases heb : e = b
  · subst hac heb
    simp only [if_true, sum_ite_eq, sum_ite_eq', mem_univ]
    abel
  · subst hac
    simp only [if_true, heb, if_false, sum_ite_eq, sum_ite_eq', mem_univ, sum_const_zero]
    abel
  · subst heb
    simp only [if_true, hac, if_false, sum_ite_eq, sum_ite_eq', mem_univ, sum_const_zero]
    abel
  · simp only [hac, heb, if_false, sum_ite_eq, sum_ite_eq', mem_univ, sum_const_zero, if_true]
    abel

lemma Qg_law (a b c e : Fin d) (y : A) :
    cm (L.g c e) (Qg L a b y) = Qg L a b (cm (L.g c e) y)
      - (if a = c then Qg L e b y else 0) + (if e = b then Qg L a c y else 0) := by
  unfold Qg
  simp only [adg_eq_cm]
  rw [cm_sum]
  simp_rw [cm_cm_mul, gcomm, cm_sub_left, cm_ite_left]
  simp only [sum_add_distrib, sub_mul, mul_sub, ite_mul, zero_mul, mul_ite, mul_zero,
    sum_sub_distrib]
  by_cases hac : a = c <;> by_cases heb : e = b
  · subst hac heb
    simp only [if_true, sum_ite_eq, sum_ite_eq', mem_univ]
    abel
  · subst hac
    simp only [if_true, heb, if_false, sum_ite_eq, sum_ite_eq', mem_univ, sum_const_zero]
    abel
  · subst heb
    simp only [if_true, hac, if_false, sum_ite_eq, sum_ite_eq', mem_univ, sum_const_zero]
    abel
  · simp only [hac, heb, if_false, sum_ite_eq, sum_ite_eq', mem_univ, sum_const_zero, if_true]
    abel

/-- **The law of `K`**: `K_ab ∘ J_ce = J_ce ∘ K_ab + δ_ac K_eb - δ_be K_ac`. -/
lemma Kg_law (a b c e : Fin d) (y : A) :
    Kg L a b (adg L c e y) = adg L c e (Kg L a b y)
      + (if a = c then Kg L e b y else 0) - (if b = e then Kg L a c y else 0) := by
  have h1 := Pg_law L a b c e y
  have h2 := Qg_law L a b c e y
  simp only [adg_eq_cm, Kg] at *
  rw [show cm (L.g c e) (Pg L a b y - Qg L a b y) = cm (L.g c e) (Pg L a b y)
    - cm (L.g c e) (Qg L a b y) by unfold cm; noncomm_ring, h1, h2]
  by_cases hac : a = c <;> by_cases heb : b = e
  · simp only [hac, heb, if_true]; abel
  · simp only [hac, heb, if_true, if_false, show ¬ e = b from fun h => heb h.symm]; abel
  · simp only [hac, heb, if_true, if_false]; abel
  · simp only [hac, heb, if_false, show ¬ e = b from fun h => heb h.symm]; abel

/-- **The law of `S`**: with `F_ab = S_ba`, `F_ab ∘ J_ce = J_ce ∘ F_ab + δ_ac F_eb - δ_be F_ac`. -/
lemma acg_law (a b c e : Fin d) (y : A) :
    acg L b a (adg L c e y) = adg L c e (acg L b a y)
      + (if a = c then acg L b e y else 0) - (if b = e then acg L c a y else 0) := by
  have h : acg L b a (adg L c e y) = adg L c e (acg L b a y)
      - ((cm (L.g c e) (L.g b a)) * y + y * cm (L.g c e) (L.g b a)) := by
    unfold acg adg cm; noncomm_ring
  rw [h, gcomm]
  by_cases hac : a = c <;> by_cases heb : b = e
  · subst hac heb; simp only [if_true, acg]; noncomm_ring
  · subst hac
    simp only [if_true, show ¬ e = b from fun h => heb h.symm, heb, if_false, acg]
    noncomm_ring
  · subst heb; simp only [if_true, show ¬ a = c from hac, if_false, acg]; noncomm_ring
  · simp only [show ¬ e = b from fun h => heb h.symm, hac, heb, if_false]; noncomm_ring

/-! ### Casimir identities -/

lemma casK_g_left (b a : Fin d) (y : A) :
    L.casK (L.g b a) y = ∑ x, (L.g x a * cm (L.g b x) y - L.g b x * cm (L.g x a) y) := by
  unfold GlRel.casK
  have h : ∀ e f, (L.g e f * L.g b a - L.g b a * L.g e f) * (L.g f e * y - y * L.g f e)
      = ((if f = b then L.g e a else 0) - (if a = e then L.g b f else 0)) * cm (L.g f e) y := by
    intro e f; rw [← gcomm]; rfl
  simp_rw [h, sub_mul, ite_mul, zero_mul, sum_sub_distrib]
  rw [sum_comm (f := fun e f => if a = e then L.g b f * cm (L.g f e) y else 0)]
  simp only [sum_ite_eq', sum_ite_eq, mem_univ, if_true]

lemma casK_g_right (b a : Fin d) (y : A) :
    L.casK y (L.g b a) = ∑ x, (cm (L.g b x) y * L.g x a - cm (L.g x a) y * L.g b x) := by
  unfold GlRel.casK
  have h : ∀ e f, (L.g e f * y - y * L.g e f) * (L.g f e * L.g b a - L.g b a * L.g f e)
      = cm (L.g e f) y * ((if e = b then L.g f a else 0) - (if a = f then L.g b e else 0)) := by
    intro e f; rw [← gcomm]; rfl
  simp_rw [h, mul_sub, mul_ite, mul_zero, sum_sub_distrib]
  rw [sum_comm (f := fun e f => if a = f then cm (L.g e f) y * L.g b e else 0)]
  simp [sum_ite_eq', sum_ite_eq]

lemma cas_g' (a b : Fin d) :
    L.cas (L.g a b) = (d : ℂ) • L.g a b - if a = b then (s : ℂ) • (1 : A) else 0 := L.cas_g a b

/-- `𝒞` commutes with every `J_ce`. -/
lemma cas_adg (c e : Fin d) (y : A) : L.cas (adg L c e y) = adg L c e (L.cas y) := by
  unfold adg
  rw [show L.cas (L.g c e * y - y * L.g c e) = L.cas (L.g c e * y) - L.cas (y * L.g c e) from
    L.casL.map_sub _ _, L.cas_mul, L.cas_mul, cas_g', casK_g_left, casK_g_right]
  have hJ : ∀ x, L.g x e * cm (L.g c x) y - L.g c x * cm (L.g x e) y
      - (cm (L.g c x) y * L.g x e - cm (L.g x e) y * L.g c x)
      = cm (cm (L.g x e) (L.g c x)) y := by intro x; unfold cm; noncomm_ring
  have hs : ∑ x, (L.g x e * cm (L.g c x) y - L.g c x * cm (L.g x e) y)
      - ∑ x, (cm (L.g c x) y * L.g x e - cm (L.g x e) y * L.g c x)
      = ∑ x, cm (cm (L.g x e) (L.g c x)) y := by rw [← sum_sub_distrib]; simp_rw [hJ]
  have hs2 : ∑ x, cm (cm (L.g x e) (L.g c x)) y = -((d : ℂ) • cm (L.g c e) y) := by
    simp_rw [gcomm, cm_sub_left, cm_ite_left]
    rw [sum_sub_distrib]
    simp only [if_true, sum_const, card_univ, Fintype.card_fin]
    have h0 : ∑ x : Fin d, (if e = c then cm (L.g x x) y else 0) = 0 := by
      by_cases hec : e = c
      · simp only [hec, if_true]
        have : ∑ x : Fin d, cm (L.g x x) y = cm (∑ x, L.g x x) y := by
          unfold cm; rw [sum_mul, mul_sum, sum_sub_distrib]
        rw [this, L.tr]; unfold cm; simp
      · simp [hec]
    rw [h0, zero_sub, ← Nat.cast_smul_eq_nsmul ℂ]
  have key : L.casK (L.g c e) y - L.casK y (L.g c e) = -((d : ℂ) • cm (L.g c e) y) := by
    rw [casK_g_left, casK_g_right, hs, hs2]
  rw [← casK_g_left, ← casK_g_right]
  have e1 : (((d : ℂ) • L.g c e - if c = e then (s : ℂ) • (1 : A) else 0) * y + L.g c e * L.cas y
      + L.casK (L.g c e) y)
      - (L.cas y * L.g c e + y * ((d : ℂ) • L.g c e - if c = e then (s : ℂ) • (1 : A) else 0)
      + L.casK y (L.g c e))
      = (d : ℂ) • cm (L.g c e) y + (L.g c e * L.cas y - L.cas y * L.g c e)
        + (L.casK (L.g c e) y - L.casK y (L.g c e))
        - ((if c = e then (s : ℂ) • (1 : A) else 0) * y - y * (if c = e then (s : ℂ) • (1 : A) else 0))
      := by
    unfold cm; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
  rw [e1, key]
  have : (if c = e then (s : ℂ) • (1 : A) else 0) * y - y * (if c = e then (s : ℂ) • (1 : A) else 0)
      = 0 := by split_ifs <;> simp
  rw [this]; abel

/-- `[𝒞, S_ba] Y = Σ_x (S_xa J_bx - S_bx J_xa) Y + d S_ba Y - 2 s δ_ab Y`. -/
lemma cas_acg (b a : Fin d) (y : A) :
    L.cas (acg L b a y) - acg L b a (L.cas y)
      = ∑ x, (acg L x a (adg L b x y) - acg L b x (adg L x a y)) + (d : ℂ) • acg L b a y
        - if b = a then (2 * (s : ℂ)) • y else 0 := by
  unfold acg
  rw [L.cas_add, L.cas_mul, L.cas_mul, cas_g', casK_g_left, casK_g_right]
  have hx : ∀ x, (L.g x a * cm (L.g b x) y - L.g b x * cm (L.g x a) y)
      + (cm (L.g b x) y * L.g x a - cm (L.g x a) y * L.g b x)
      = (L.g x a * adg L b x y + adg L b x y * L.g x a)
        - (L.g b x * adg L x a y + adg L x a y * L.g b x) := by
    intro x; simp only [adg_eq_cm]; abel
  have hs : ∑ x, (L.g x a * cm (L.g b x) y - L.g b x * cm (L.g x a) y)
      + ∑ x, (cm (L.g b x) y * L.g x a - cm (L.g x a) y * L.g b x)
      = ∑ x, ((L.g x a * adg L b x y + adg L b x y * L.g x a)
        - (L.g b x * adg L x a y + adg L x a y * L.g b x)) := by
    rw [← sum_add_distrib]; simp_rw [hx]
  split_ifs with hba
  · simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, sub_mul, mul_sub, smul_add]
    rw [← hs]
    have : (2 * (s : ℂ)) • y = (s : ℂ) • y + (s : ℂ) • y := by rw [mul_smul, two_smul]
    rw [this]; abel
  · simp only [sub_zero, smul_mul_assoc, mul_smul_comm, smul_add]
    rw [← hs]; abel

/-- `2 K_ab = Σ_x (S_xa J_bx - S_bx J_xa) + Σ_x (J_xa J_bx + J_bx J_xa)`. -/
lemma two_Kg (a b : Fin d) (y : A) :
    (2 : ℂ) • Kg L a b y
      = ∑ x, (acg L x a (adg L b x y) - acg L b x (adg L x a y))
        + ∑ x, (adg L x a (adg L b x y) + adg L b x (adg L x a y)) := by
  rw [Kg_eq, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold acg adg; rw [two_smul]; noncomm_ring

/-! ### The highest weight vector `G_1d^m` -/

/-- A derivation identity: `[h, x^m] = m λ x^m` when `[h, x] = λ x`. -/
lemma cm_pow_of_cm (h x : A) (c : ℂ) (hx : cm h x = c • x) (m : ℕ) :
    cm h (x ^ m) = ((m : ℂ) * c) • x ^ m := by
  induction m with
  | zero => simp [cm]
  | succ m ih =>
    have : cm h (x ^ (m + 1)) = cm h (x ^ m) * x + x ^ m * cm h x := by
      rw [pow_succ]; unfold cm; noncomm_ring
    rw [this, ih, hx, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
    congr 1; push_cast; ring

/-- The first index `1`. -/
def i1 (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

/-- The last index `d`. -/
def iD (hd : 2 ≤ d) : Fin d := ⟨d - 1, by omega⟩

lemma i1_ne_iD (hd : 2 ≤ d) : i1 hd ≠ iD hd := by
  intro h; have := congrArg Fin.val h; simp [i1, iD] at this; omega

/-- `[G_ab, G_1d] = 0` for `a < b`. -/
lemma cm_g_raise (hd : 2 ≤ d) {a b : Fin d} (hab : a < b) :
    cm (L.g a b) (L.g (i1 hd) (iD hd)) = 0 := by
  rw [gcomm]
  have h1 : ¬ b = i1 hd := by
    intro h; have := congrArg Fin.val h; simp [i1] at this
    have : a.val < b.val := hab; omega
  have h2 : ¬ iD hd = a := by
    intro h; have := congrArg Fin.val h; simp [iD] at this
    have : a.val < b.val := hab; have := b.isLt; omega
  simp [h1, h2]

/-- The weight: `[G_aa, G_1d] = (δ_a1 - δ_ad) G_1d`. -/
lemma cm_g_diag (hd : 2 ≤ d) (a : Fin d) :
    cm (L.g a a) (L.g (i1 hd) (iD hd))
      = ((if a = i1 hd then (1 : ℂ) else 0) - (if a = iD hd then 1 else 0)) • L.g (i1 hd) (iD hd) := by
  rw [gcomm]
  by_cases h1 : a = i1 hd <;> by_cases h2 : a = iD hd
  · exact absurd (h1.symm.trans h2) (i1_ne_iD hd)
  · subst h1; simp [h2, show ¬ iD hd = i1 hd from fun h => i1_ne_iD hd h.symm]
  · subst h2; simp [h1]
  · simp [h1, h2, show ¬ iD hd = a from fun h => h2 h.symm]

/-- `G_1d^m` is annihilated by the raising operators `J_ab`, `a < b`. -/
lemma hw_raise (hd : 2 ≤ d) {a b : Fin d} (hab : a < b) (m : ℕ) :
    adg L a b (L.g (i1 hd) (iD hd) ^ m) = 0 := by
  rw [adg_eq_cm, cm_pow_of_cm _ _ 0 (by rw [cm_g_raise L hd hab, zero_smul]) m]; simp

/-- `G_1d^m` has weight `m(ε_1 - ε_d)`. -/
lemma hw_weight (hd : 2 ≤ d) (a : Fin d) (m : ℕ) :
    adg L a a (L.g (i1 hd) (iD hd) ^ m)
      = ((m : ℂ) * ((if a = i1 hd then (1 : ℂ) else 0) - (if a = iD hd then 1 else 0)))
        • L.g (i1 hd) (iD hd) ^ m := by
  rw [adg_eq_cm, cm_pow_of_cm _ _ _ (cm_g_diag L hd a) m]

lemma cm_g1x (hd : 2 ≤ d) (x : Fin d) (m : ℕ) :
    cm (L.g (i1 hd) x) (L.g (i1 hd) (iD hd) ^ m)
      = ((m : ℂ) * (if x = i1 hd then 1 else 0)) • L.g (i1 hd) (iD hd) ^ m := by
  apply cm_pow_of_cm
  rw [gcomm]
  simp only [show ¬ iD hd = i1 hd from fun h => i1_ne_iD hd h.symm, if_false, sub_zero]
  split_ifs <;> simp_all

lemma cm_gxd (hd : 2 ≤ d) (x : Fin d) (m : ℕ) :
    cm (L.g x (iD hd)) (L.g (i1 hd) (iD hd) ^ m)
      = ((m : ℂ) * -(if x = iD hd then 1 else 0)) • L.g (i1 hd) (iD hd) ^ m := by
  apply cm_pow_of_cm
  rw [gcomm]
  simp only [show ¬ iD hd = i1 hd from fun h => i1_ne_iD hd h.symm, if_false, zero_sub]
  by_cases h : x = iD hd
  · subst h; simp
  · simp [h, show ¬ iD hd = x from fun h' => h h'.symm]

/-- **`𝒞 G_1d^m = c_m G_1d^m`**, `c_m = m(m+d-1)`. -/
lemma hw_cas (hd : 2 ≤ d) (m : ℕ) :
    L.cas (L.g (i1 hd) (iD hd) ^ m) = ((GlRel.cD d m : ℕ) : ℂ) • L.g (i1 hd) (iD hd) ^ m := by
  induction m with
  | zero => simp [GlRel.cD, L.cas_one]
  | succ m ih =>
    have hK : L.casK (L.g (i1 hd) (iD hd)) (L.g (i1 hd) (iD hd) ^ m)
        = (2 * (m : ℂ)) • L.g (i1 hd) (iD hd) ^ (m + 1) := by
      rw [casK_g_left]
      have hx : ∀ x, L.g x (iD hd) * cm (L.g (i1 hd) x) (L.g (i1 hd) (iD hd) ^ m)
          - L.g (i1 hd) x * cm (L.g x (iD hd)) (L.g (i1 hd) (iD hd) ^ m)
          = (if x = i1 hd then (m : ℂ) • L.g (i1 hd) (iD hd) ^ (m + 1) else 0)
            + (if x = iD hd then (m : ℂ) • L.g (i1 hd) (iD hd) ^ (m + 1) else 0) := by
        intro x
        rw [cm_g1x L hd, cm_gxd L hd]
        by_cases h1 : x = i1 hd <;> by_cases h2 : x = iD hd
        · exact absurd (h1.symm.trans h2) (i1_ne_iD hd)
        · subst h1; simp [h2, pow_succ']
        · subst h2; simp [h1, pow_succ']
        · simp [h1, h2]
      simp_rw [hx]
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
      simp only [mem_univ, if_true]
      rw [two_mul, add_smul]
    have hc : ((GlRel.cD d (m + 1) : ℕ) : ℂ) = (d : ℂ) + ((GlRel.cD d m : ℕ) : ℂ) + 2 * m := by
      unfold GlRel.cD
      have e1 : m + 1 + d - 1 = m + d := by omega
      have e2 : m + d - 1 = m + (d - 1) := by omega
      rw [e1, e2]; push_cast [show 1 ≤ d by omega]; ring
    rw [pow_succ', L.cas_mul, ih, cas_g', hK]
    simp only [show ¬ i1 hd = iD hd from i1_ne_iD hd, if_false, sub_zero]
    rw [hc, smul_mul_assoc, mul_smul_comm, ← pow_succ', add_smul, add_smul]

/-- `S_1d G_1d^m = 2 G_1d^{m+1}`. -/
lemma acg_hw (hd : 2 ≤ d) (m : ℕ) :
    acg L (i1 hd) (iD hd) (L.g (i1 hd) (iD hd) ^ m) = (2 : ℂ) • L.g (i1 hd) (iD hd) ^ (m + 1) := by
  unfold acg; rw [← pow_succ', ← pow_succ, two_smul]

end Kpz.Rows.Finite
