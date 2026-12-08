import Kpz.LaxFamily.WedgeDefs

/-!
# The fermionic Fock space and the generators `e^∧_pq` of `∧^a ℂ^d`

Algebra behind sec:wedge: the canonical anticommutation relations of the
Jordan–Wigner operators `c_p` (`fockC`), the relations of `e_pq = c_p^* c_q` that follow from them,
and the restriction to the `a`-particle space `∧^a ℂ^d`.

* `CAR`: a family `c_p`, `c_p^†` in a ring with `{c_p, c_q} = {c_p^†, c_q^†} = 0` and
  `{c_p, c_q^†} = δ_pq`. For `e_pq = c_p^† c_q`: the `𝔤𝔩(d)` relations
  `[e_pq, e_rt] = δ_qr e_pt - δ_tp e_rq` (`CAR.comm`) and the quadratic relation
  `e_qp e_tr + e_tp e_qr = δ_pt e_qr + δ_pq e_tr` (`CAR.wanti`), which expresses that
  `∧^a ℂ^d` is an exterior (not a symmetric) power.
* `fockCAR`: the matrices `fockC d p` and their adjoints satisfy the relations.
* `wedgeRel`: the matrices `wedgeE w p q` of `e^∧_pq` on `∧^a ℂ^d` satisfy the `𝔤𝔩(d)`
  relations, the quadratic relation and `Σ_p e^∧_pp = a`; they are real, with
  `(e^∧_pq)^* = e^∧_qp`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset
open scoped Kronecker

namespace Kpz.LaxFamily

/-! ### Abstract canonical anticommutation relations -/

/-- Annihilation and creation operators `c_p`, `c_p^†` in a ring satisfying the CAR. -/
structure CAR (R : Type*) [Ring R] (d : ℕ) where
  c : Fin d → R
  cd : Fin d → R
  anti : ∀ p q, c p * c q = -(c q * c p)
  anti' : ∀ p q, cd p * cd q = -(cd q * cd p)
  canon : ∀ p q, c p * cd q = (if p = q then 1 else 0) - cd q * c p

namespace CAR

variable {R : Type*} [Ring R] {d : ℕ} (F : CAR R d)

/-- `e_pq = c_p^† c_q`. -/
def e (p q : Fin d) : R := F.cd p * F.c q

/-- The number operator `N = Σ_p e_pp`. -/
def num : R := ∑ p, F.e p p

lemma canon' (p q : Fin d) : F.cd q * F.c p = (if p = q then 1 else 0) - F.c p * F.cd q := by
  rw [F.canon]; abel

lemma e_cd (p q r : Fin d) :
    F.e p q * F.cd r = (if q = r then F.cd p else 0) + F.cd r * F.e p q := by
  have h : F.e p q * F.cd r = F.cd p * (F.c q * F.cd r) := by unfold e; noncomm_ring
  rw [h, F.canon]
  unfold e
  have ha := F.anti' p r
  by_cases hqr : q = r
  · rw [if_pos hqr, if_pos hqr]
    calc F.cd p * (1 - F.cd r * F.c q) = F.cd p - (F.cd p * F.cd r) * F.c q := by noncomm_ring
      _ = _ := by rw [ha]; noncomm_ring
  · rw [if_neg hqr, if_neg hqr]
    calc F.cd p * (0 - F.cd r * F.c q) = -((F.cd p * F.cd r) * F.c q) := by noncomm_ring
      _ = _ := by rw [ha]; noncomm_ring

lemma e_c (p q r : Fin d) :
    F.e p q * F.c r = F.c r * F.e p q - (if p = r then F.c q else 0) := by
  have h : F.e p q * F.c r = -(F.cd p * F.c r * F.c q) := by
    unfold e; rw [mul_assoc, F.anti, mul_neg, mul_assoc]
  rw [h, F.canon' r p]
  unfold e
  by_cases hpr : p = r
  · rw [if_pos hpr.symm, if_pos hpr]; noncomm_ring
  · rw [if_neg (Ne.symm hpr), if_neg hpr]; noncomm_ring

/-- The `𝔤𝔩(d)` relations `[e_pq, e_rt] = δ_qr e_pt - δ_tp e_rq`. -/
lemma comm (p q r t : Fin d) :
    F.e p q * F.e r t - F.e r t * F.e p q
      = (if q = r then F.e p t else 0) - (if t = p then F.e r q else 0) := by
  have h1 : F.e p q * F.e r t = F.e p q * F.cd r * F.c t := by unfold e; noncomm_ring
  have h3 : F.cd r * (F.c t * F.e p q) = F.e r t * F.e p q := by unfold e; noncomm_ring
  rw [h1, F.e_cd, add_mul, mul_assoc (F.cd r), F.e_c, mul_sub, h3, ite_mul, zero_mul, mul_ite,
    mul_zero]
  have e1 : F.cd p * F.c t = F.e p t := rfl
  have e2 : F.cd r * F.c q = F.e r q := rfl
  rw [e1, e2]
  by_cases htp : t = p
  · rw [if_pos htp.symm, if_pos htp]; abel
  · rw [if_neg (Ne.symm htp), if_neg htp]; abel

/-- The quadratic relation `e_qp e_tr + e_tp e_qr = δ_pt e_qr + δ_pq e_tr` of `∧^a ℂ^d`. -/
lemma wanti (q p t r : Fin d) :
    F.e q p * F.e t r + F.e t p * F.e q r
      = (if p = t then F.e q r else 0) + (if p = q then F.e t r else 0) := by
  have h1 : F.e q p * F.e t r
      = (if p = t then F.e q r else 0) - F.cd q * F.cd t * F.c p * F.c r := by
    have : F.e q p * F.e t r = F.cd q * (F.c p * F.cd t) * F.c r := by unfold e; noncomm_ring
    rw [this, F.canon]
    by_cases h : p = t
    · rw [if_pos h, if_pos h]; unfold e; noncomm_ring
    · rw [if_neg h, if_neg h]; noncomm_ring
  have h2 : F.e t p * F.e q r
      = (if p = q then F.e t r else 0) + F.cd q * F.cd t * F.c p * F.c r := by
    have : F.e t p * F.e q r = F.cd t * (F.c p * F.cd q) * F.c r := by unfold e; noncomm_ring
    rw [this, F.canon]
    have ha := F.anti' t q
    by_cases h : p = q
    · rw [if_pos h, if_pos h]
      unfold e
      calc F.cd t * (1 - F.cd q * F.c p) * F.c r
          = F.cd t * F.c r - (F.cd t * F.cd q) * F.c p * F.c r := by noncomm_ring
        _ = _ := by rw [ha]; noncomm_ring
    · rw [if_neg h, if_neg h]
      calc F.cd t * (0 - F.cd q * F.c p) * F.c r = -((F.cd t * F.cd q) * F.c p * F.c r) := by
            noncomm_ring
        _ = _ := by rw [ha]; noncomm_ring
  rw [h1, h2]; abel

lemma num_c (r : Fin d) : F.num * F.c r = F.c r * F.num - F.c r := by
  unfold num
  rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [F.e_c]
  rw [Finset.sum_sub_distrib]
  simp

lemma num_cd (r : Fin d) : F.num * F.cd r = F.cd r * F.num + F.cd r := by
  unfold num
  rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [F.e_cd]
  rw [Finset.sum_add_distrib, add_comm]
  simp

lemma num_e (p q : Fin d) : F.num * F.e p q = F.e p q * F.num := by
  have : F.num * F.e p q = F.num * F.cd p * F.c q := by unfold e; rw [mul_assoc]
  rw [this, F.num_cd, add_mul, mul_assoc, F.num_c]
  unfold e
  simp only [mul_sub, mul_assoc]; abel

/-- The image of a CAR family under a ring homomorphism. -/
def map {R' : Type*} [Ring R'] (f : R →+* R') : CAR R' d where
  c p := f (F.c p)
  cd p := f (F.cd p)
  anti p q := by rw [← map_mul, F.anti, map_neg, map_mul]
  anti' p q := by rw [← map_mul, F.anti', map_neg, map_mul]
  canon p q := by rw [← map_mul, F.canon, map_sub, map_mul]; split_ifs <;> simp

lemma map_e {R' : Type*} [Ring R'] (f : R →+* R') (p q : Fin d) :
    (F.map f).e p q = f (F.e p q) := by
  simp [map, e, map_mul]

lemma map_num {R' : Type*} [Ring R'] (f : R →+* R') : (F.map f).num = f F.num := by
  simp [num, map_e, map_sum]

end CAR

/-! ### The Jordan–Wigner operators -/

section JW

variable {d : ℕ}

/-- The Jordan–Wigner sign `(-1)^{#{i ∈ J : i < p}}`. -/
def jsg (J : Finset (Fin d)) (p : Fin d) : ℂ := (-1) ^ (J.filter (· < p)).card

lemma jsg_mul_self (J : Finset (Fin d)) (p : Fin d) : jsg J p * jsg J p = 1 := by
  unfold jsg; rw [← pow_add, ← two_mul, pow_mul]; simp

lemma star_jsg (J : Finset (Fin d)) (p : Fin d) : star (jsg J p) = jsg J p := by
  simp [jsg]

lemma jsg_insert_of_not_lt {J : Finset (Fin d)} {p q : Fin d} (h : ¬ q < p) :
    jsg (insert q J) p = jsg J p := by
  unfold jsg; rw [Finset.filter_insert, if_neg h]

lemma jsg_insert_of_lt {J : Finset (Fin d)} {p q : Fin d} (h : q < p) (hq : q ∉ J) :
    jsg (insert q J) p = -jsg J p := by
  unfold jsg
  rw [Finset.filter_insert, if_pos h,
    Finset.card_insert_of_notMem (fun h' => hq (Finset.mem_filter.mp h').1), pow_succ]
  ring

lemma jsg_erase_of_not_lt {J : Finset (Fin d)} {p q : Fin d} (h : ¬ q < p) :
    jsg (J.erase q) p = jsg J p := by
  unfold jsg
  have hq : q ∉ J.filter (· < p) := fun h' => h (Finset.mem_filter.mp h').2
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem hq]

lemma jsg_erase_of_lt {J : Finset (Fin d)} {p q : Fin d} (h : q < p) (hq : q ∈ J) :
    jsg (J.erase q) p = -jsg J p := by
  have hm : q ∈ J.filter (· < p) := Finset.mem_filter.mpr ⟨hq, h⟩
  have e := jsg_insert_of_lt (J := J.erase q) h (Finset.notMem_erase q J)
  rw [Finset.insert_erase hq] at e
  rw [e]; ring

lemma fockC_apply (p : Fin d) (I J : Finset (Fin d)) :
    fockC d p I J = if p ∈ J ∧ I = J.erase p then jsg J p else 0 := rfl

lemma fockC_apply' (p : Fin d) (I J : Finset (Fin d)) :
    fockC d p I J = if p ∉ I ∧ J = insert p I then jsg J p else 0 := by
  rw [fockC_apply]
  have : (p ∈ J ∧ I = J.erase p) ↔ (p ∉ I ∧ J = insert p I) := by
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨Finset.notMem_erase p J, (Finset.insert_erase h1).symm⟩
    · rintro ⟨h1, rfl⟩; exact ⟨Finset.mem_insert_self p I, (Finset.erase_insert h1).symm⟩
  simp only [this]

lemma fockC_star (p : Fin d) (I J : Finset (Fin d)) : star (fockC d p I J) = fockC d p I J := by
  rw [fockC_apply]; split_ifs <;> simp [star_jsg]

lemma fockC_conjTranspose_apply (p : Fin d) (I J : Finset (Fin d)) :
    (fockC d p)ᴴ I J = fockC d p J I := by
  rw [conjTranspose_apply, fockC_star]

lemma mul_fockC_apply (B : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) (p : Fin d)
    (I K : Finset (Fin d)) :
    (B * fockC d p) I K = if p ∈ K then B I (K.erase p) * jsg K p else 0 := by
  rw [Matrix.mul_apply]
  simp only [fockC_apply, mul_ite, mul_zero]
  by_cases hp : p ∈ K
  · rw [if_pos hp, Finset.sum_eq_single (K.erase p)]
    · simp [hp]
    · intro J _ hJ; rw [if_neg]; rintro ⟨_, h⟩; exact hJ h
    · simp
  · rw [if_neg hp]; exact Finset.sum_eq_zero fun J _ => by rw [if_neg]; rintro ⟨h, _⟩; exact hp h

lemma fockC_mul_apply (B : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) (p : Fin d)
    (I K : Finset (Fin d)) :
    (fockC d p * B) I K = if p ∉ I then jsg (insert p I) p * B (insert p I) K else 0 := by
  rw [Matrix.mul_apply]
  simp only [fockC_apply', ite_mul, zero_mul]
  by_cases hp : p ∉ I
  · rw [if_pos hp, Finset.sum_eq_single (insert p I)]
    · simp [hp]
    · intro J _ hJ; rw [if_neg]; rintro ⟨_, h⟩; exact hJ h
    · simp
  · rw [if_neg hp]; exact Finset.sum_eq_zero fun J _ => by rw [if_neg]; rintro ⟨h, _⟩; exact hp h

lemma fockC_anti (p q : Fin d) : fockC d p * fockC d q = -(fockC d q * fockC d p) := by
  ext I K
  rw [Matrix.neg_apply, mul_fockC_apply, mul_fockC_apply, fockC_apply, fockC_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  by_cases hq : q ∈ K <;> by_cases hp : p ∈ K
  · rw [if_pos hq, if_pos hp]
    have hpe : p ∈ K.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
    have hqe : q ∈ K.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩
    simp only [hpe, hqe, true_and, Finset.erase_right_comm (s := K) (a := q) (b := p)]
    split_ifs
    · rcases lt_or_gt_of_ne hpq with h | h
      · rw [jsg_erase_of_not_lt (not_lt.mpr h.le), jsg_erase_of_lt h hp]; ring
      · rw [jsg_erase_of_lt h hq, jsg_erase_of_not_lt (not_lt.mpr h.le)]; ring
    · simp
  · rw [if_pos hq, if_neg hp]
    have : p ∉ K.erase q := fun h => hp (Finset.mem_of_mem_erase h)
    simp [this]
  · rw [if_neg hq, if_pos hp]
    have : q ∉ K.erase p := fun h => hq (Finset.mem_of_mem_erase h)
    simp [this]
  · simp [hq, hp]

lemma fockC_cd_apply (p q : Fin d) (I K : Finset (Fin d)) :
    (fockC d p * (fockC d q)ᴴ) I K
      = if p ∉ I ∧ q ∈ insert p I ∧ K = (insert p I).erase q
        then jsg (insert p I) p * jsg (insert p I) q else 0 := by
  rw [fockC_mul_apply, fockC_conjTranspose_apply, fockC_apply]
  by_cases hp : p ∉ I
  · simp only [hp, true_and, if_true, not_true_eq_false, not_false_eq_true]
    split_ifs <;> simp
  · simp [hp]

lemma cd_fockC_apply (p q : Fin d) (I K : Finset (Fin d)) :
    ((fockC d q)ᴴ * fockC d p) I K
      = if p ∈ K ∧ q ∈ I ∧ K.erase p = I.erase q then jsg I q * jsg K p else 0 := by
  rw [mul_fockC_apply, fockC_conjTranspose_apply, fockC_apply]
  by_cases hp : p ∈ K
  · simp only [hp, true_and, if_true]
    split_ifs <;> simp
  · simp [hp]

lemma fockC_canon (p q : Fin d) :
    fockC d p * (fockC d q)ᴴ = (if p = q then 1 else 0) - (fockC d q)ᴴ * fockC d p := by
  rw [eq_sub_iff_add_eq]
  ext I K
  rw [Matrix.add_apply, fockC_cd_apply, cd_fockC_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl, Matrix.one_apply]
    by_cases hpI : p ∈ I
    · have h1 : ¬ (p ∉ I ∧ p ∈ insert p I ∧ K = (insert p I).erase p) := fun h => h.1 hpI
      rw [if_neg h1, zero_add]
      by_cases hIK : I = K
      · subst hIK; rw [if_pos ⟨hpI, hpI, rfl⟩, if_pos rfl, jsg_mul_self]
      · rw [if_neg hIK, if_neg]
        rintro ⟨hK, -, he⟩
        apply hIK
        rw [← Finset.insert_erase hpI, ← Finset.insert_erase hK, he]
    · have h2 : ¬ (p ∈ K ∧ p ∈ I ∧ K.erase p = I.erase p) := fun h => hpI h.2.1
      rw [if_neg h2, add_zero, Finset.erase_insert hpI]
      by_cases hIK : I = K
      · subst hIK; rw [if_pos ⟨hpI, Finset.mem_insert_self p I, rfl⟩, if_pos rfl, jsg_mul_self]
      · rw [if_neg hIK, if_neg]; rintro ⟨-, -, h⟩; exact hIK h.symm
  · rw [if_neg hpq, Matrix.zero_apply]
    have hins : q ∈ insert p I ↔ q ∈ I := by
      rw [Finset.mem_insert]; exact ⟨fun h => h.resolve_left (Ne.symm hpq), Or.inr⟩
    have hiff : (p ∉ I ∧ q ∈ insert p I ∧ K = (insert p I).erase q)
        ↔ (p ∈ K ∧ q ∈ I ∧ K.erase p = I.erase q) := by
      rw [hins, Finset.erase_insert_of_ne hpq]
      constructor
      · rintro ⟨h1, h2, rfl⟩
        refine ⟨Finset.mem_insert_self p _, h2, ?_⟩
        rw [Finset.erase_insert (fun h => h1 (Finset.mem_of_mem_erase h))]
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun h => ?_, h2, ?_⟩
        · have : p ∈ I.erase q := Finset.mem_erase.mpr ⟨hpq, h⟩
          rw [← h3] at this
          exact Finset.notMem_erase p K this
        · rw [← h3, Finset.insert_erase h1]
    by_cases hc : p ∈ K ∧ q ∈ I ∧ K.erase p = I.erase q
    · rw [if_pos (hiff.mpr hc), if_pos hc]
      obtain ⟨h1, h2, h3⟩ := hc
      obtain ⟨hpI, -, hK⟩ := hiff.mpr ⟨h1, h2, h3⟩
      rw [Finset.erase_insert_of_ne hpq] at hK
      rw [jsg_insert_of_not_lt (lt_irrefl p), hK, jsg_insert_of_not_lt (lt_irrefl p)]
      rcases lt_or_gt_of_ne hpq with h | h
      · rw [jsg_insert_of_lt h hpI, jsg_erase_of_not_lt (not_lt.mpr h.le)]; ring
      · rw [jsg_insert_of_not_lt (not_lt.mpr h.le), jsg_erase_of_lt h h2]; ring
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, add_zero]

/-- The Jordan–Wigner operators satisfy the CAR. -/
def fockCAR (d : ℕ) : CAR (Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) d where
  c := fockC d
  cd p := (fockC d p)ᴴ
  anti := fockC_anti
  anti' p q := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, fockC_anti, conjTranspose_neg]
  canon := fockC_canon

lemma fockCAR_e_apply (p q : Fin d) (I K : Finset (Fin d)) :
    (fockCAR d).e p q I K = if q ∈ K ∧ p ∈ I ∧ K.erase q = I.erase p then jsg I p * jsg K q else 0 :=
  cd_fockC_apply q p I K

lemma fockCAR_e_star (p q : Fin d) (I K : Finset (Fin d)) :
    star ((fockCAR d).e p q I K) = (fockCAR d).e p q I K := by
  rw [fockCAR_e_apply]; split_ifs <;> simp [star_jsg]

lemma fockCAR_e_conjTranspose (p q : Fin d) : ((fockCAR d).e p q)ᴴ = (fockCAR d).e q p := by
  show ((fockC d p)ᴴ * fockC d q)ᴴ = (fockC d q)ᴴ * fockC d p
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

/-! ### Degrees -/

/-- `A` changes the particle number by `k`: `A_IJ ≠ 0 ⇒ |I| = |J| + k`. -/
def IsDeg (A : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) (k : ℤ) : Prop :=
  ∀ I J, A I J ≠ 0 → (I.card : ℤ) = J.card + k

lemma IsDeg.mul {A B : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ} {k l : ℤ} (hA : IsDeg A k)
    (hB : IsDeg B l) : IsDeg (A * B) (k + l) := by
  intro I J h
  rw [Matrix.mul_apply] at h
  obtain ⟨L, -, hL⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hA I L (left_ne_zero_of_mul hL), hB L J (right_ne_zero_of_mul hL)]; ring

lemma isDeg_fockC (p : Fin d) : IsDeg (fockC d p) (-1) := by
  intro I J h
  rw [fockC_apply] at h
  split_ifs at h with hc
  · obtain ⟨h1, rfl⟩ := hc
    rw [Finset.card_erase_of_mem h1]
    have : 1 ≤ J.card := Finset.card_pos.mpr ⟨p, h1⟩
    omega
  · exact absurd rfl h

lemma isDeg_fockC_cd (p : Fin d) : IsDeg (fockC d p)ᴴ 1 := by
  intro I J h
  rw [fockC_conjTranspose_apply] at h
  have := isDeg_fockC p J I h
  omega

lemma isDeg_e (p q : Fin d) : IsDeg ((fockCAR d).e p q) 0 := by
  show IsDeg ((fockC d p)ᴴ * fockC d q) 0
  have h := (isDeg_fockC_cd p).mul (isDeg_fockC q)
  rwa [show (1 : ℤ) + -1 = 0 by norm_num] at h

lemma num_apply (I K : Finset (Fin d)) :
    (fockCAR d).num I K = if I = K then (I.card : ℂ) else 0 := by
  unfold CAR.num
  rw [Matrix.sum_apply]
  by_cases hIK : I = K
  · subst hIK
    rw [if_pos rfl]
    have : ∀ p, (fockCAR d).e p p I I = if p ∈ I then (1 : ℂ) else 0 := by
      intro p; rw [fockCAR_e_apply]; by_cases hp : p ∈ I <;> simp [hp, jsg_mul_self]
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [if_neg hIK]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [fockCAR_e_apply, if_neg]
    rintro ⟨h1, h2, h3⟩
    apply hIK
    rw [← Finset.insert_erase h2, ← Finset.insert_erase h1, h3]

end JW

/-! ### The `a`-particle space -/

section Sector

variable {n d a : ℕ} (w : Fin n ≃ WIdx d a)

/-- The isometric embedding `∧^a ℂ^d → ∧ℂ^d`, `e_{w i} ↦ e_{w i}`. -/
def wemb : Matrix (Finset (Fin d)) (Fin n) ℂ := Matrix.of fun K i => if K = (w i).1 then 1 else 0

lemma mul_wemb_apply {β : Type*} (B : Matrix β (Finset (Fin d)) ℂ) (i : β) (j : Fin n) :
    (B * wemb w) i j = B i (w j).1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (w j).1]
  · simp [wemb]
  · intro K _ hK; simp [wemb, hK]
  · simp

lemma conj_wemb_mul_apply {β : Type*} (A : Matrix (Finset (Fin d)) β ℂ) (i : Fin n) (L : β) :
    ((wemb w)ᴴ * A) i L = A (w i).1 L := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (w i).1]
  · simp [wemb]
  · intro K _ hK; simp [wemb, hK]
  · simp

lemma wemb_mul_apply {β : Type*} (C : Matrix (Fin n) β ℂ) (K : Finset (Fin d)) (j : β) :
    (wemb w * C) K j = if h : K.card = a then C (w.symm ⟨K, h⟩) j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (w.symm ⟨K, h⟩)]
    · simp [wemb]
    · intro i _ hi
      have : K ≠ (w i).1 := by
        intro h'; apply hi; rw [Equiv.eq_symm_apply]; exact Subtype.ext h'.symm
      simp [wemb, this]
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : K ≠ (w i).1 := fun h' => h (h' ▸ (w i).2)
    simp [wemb, this]

lemma wemb_conj_mul : (wemb w)ᴴ * wemb w = 1 := by
  ext i j
  rw [conj_wemb_mul_apply, Matrix.one_apply]
  simp only [wemb, of_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg, if_neg h]; intro h'; exact h (w.injective (Subtype.ext h'))

lemma compress_apply (A : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ) (i j : Fin n) :
    ((wemb w)ᴴ * A * wemb w) i j = A (w i).1 (w j).1 := by
  rw [mul_wemb_apply, conj_wemb_mul_apply]

lemma wedgeE_eq (p q : Fin d) : wedgeE w p q = (wemb w)ᴴ * (fockCAR d).e p q * wemb w := by
  ext i j; rw [compress_apply]; rfl

lemma deg0_mul_wemb {A : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ} (hA : IsDeg A 0) :
    A * wemb w = wemb w * ((wemb w)ᴴ * A * wemb w) := by
  ext K j
  rw [mul_wemb_apply, wemb_mul_apply]
  split_ifs with hK
  · rw [compress_apply, Equiv.apply_symm_apply]
  · by_contra h
    have := hA K (w j).1 h
    rw [(w j).2] at this
    exact hK (by omega)

lemma compress_mul (A : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ)
    {B : Matrix (Finset (Fin d)) (Finset (Fin d)) ℂ} (hB : IsDeg B 0) :
    (wemb w)ᴴ * (A * B) * wemb w
      = ((wemb w)ᴴ * A * wemb w) * ((wemb w)ᴴ * B * wemb w) := by
  rw [Matrix.mul_assoc _ (A * B), Matrix.mul_assoc A, deg0_mul_wemb w hB]
  simp only [Matrix.mul_assoc]

lemma compress_num : (wemb w)ᴴ * (fockCAR d).num * wemb w = (a : ℂ) • 1 := by
  ext i j
  rw [compress_apply, num_apply, Matrix.smul_apply, Matrix.one_apply, (w i).2]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg, if_neg h]; · simp
    intro h'; exact h (w.injective (Subtype.ext h'))

/-- The generators `e^∧_pq` of `∧^a ℂ^d`. -/
def wedgeCAR_e := wedgeE w

lemma wedgeE_mul (p q r t : Fin d) :
    wedgeE w p q * wedgeE w r t = (wemb w)ᴴ * ((fockCAR d).e p q * (fockCAR d).e r t) * wemb w := by
  rw [wedgeE_eq, wedgeE_eq, compress_mul w _ (isDeg_e r t)]

/-- The `𝔤𝔩(d)` relations for `e^∧_pq`. -/
lemma wedgeE_comm (p q r t : Fin d) :
    wedgeE w p q * wedgeE w r t - wedgeE w r t * wedgeE w p q
      = (if q = r then wedgeE w p t else 0) - (if t = p then wedgeE w r q else 0) := by
  rw [wedgeE_mul, wedgeE_mul, ← Matrix.sub_mul, ← Matrix.mul_sub, (fockCAR d).comm]
  split_ifs <;> simp [wedgeE_eq, Matrix.mul_sub, Matrix.sub_mul]

/-- The quadratic relation of `∧^a ℂ^d`. -/
lemma wedgeE_anti (q p t r : Fin d) :
    wedgeE w q p * wedgeE w t r + wedgeE w t p * wedgeE w q r
      = (if p = t then wedgeE w q r else 0) + (if p = q then wedgeE w t r else 0) := by
  rw [wedgeE_mul, wedgeE_mul, ← Matrix.add_mul, ← Matrix.mul_add, (fockCAR d).wanti]
  split_ifs <;> simp [wedgeE_eq, Matrix.mul_add, Matrix.add_mul]

/-- `Σ_p e^∧_pp = a` on `∧^a ℂ^d`. -/
lemma wedgeE_tr : ∑ p, wedgeE w p p = (a : ℂ) • 1 := by
  simp_rw [wedgeE_eq]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← compress_num w]
  rfl

lemma wedgeE_conjTranspose (p q : Fin d) : (wedgeE w p q)ᴴ = wedgeE w q p := by
  rw [wedgeE_eq, wedgeE_eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    fockCAR_e_conjTranspose, Matrix.mul_assoc]

lemma wedgeE_map_star (p q : Fin d) : (wedgeE w p q).map star = wedgeE w p q := by
  ext i j
  simp only [Matrix.map_apply, wedgeE]
  exact fockCAR_e_star p q _ _

end Sector

end Kpz.LaxFamily
