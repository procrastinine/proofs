import Kpz.LaxFamily.SuAlg
import Kpz.LaxFamily.WedgeCoherent

/-!
# The exterior-power settings exist

For the defining representation `D` of `SU(d)` (`IsDefiningRep D`), `d ≥ 2`, `1 ≤ a ≤ d - 1`,
and a bijection `w : Fin n ≃ {I ⊆ Fin d // |I| = a}`, this file constructs the setting of
sec:wedge required by `WedgeLaxFamily`:

* `wedgeRep`: the representation `T b = π_V(t^b) = wedgeOf w (D.T b)` on `V = ∧^a ℂ^d`. The
  commutation relations hold because `wedgeOf` is a Lie algebra homomorphism (`wedgeOf_comm`);
  `V` is irreducible because the commutant of all `e^∧_pq` is `ℂ·1` (`wedge_commutant`); and
  `Tr_V(π_V(x) π_V(y)) = α Tr(xy) + β Tr x Tr y` (`trace_wedgeOf_mul`, from the relations of
  the `e^∧_pq` alone), so `τ(T^b T^c) = c δ_bc`.
* `wedgeSetting`: the setting with bond `h^{(a)} = wedgeBond w`, which is Hermitian
  (`wedgeBond_herm`), invariant (`wedgeBond_comm_wedgeOf`), swap-symmetric (`wedgeBond_swap`) and
  not a multiple of the identity (`wedgeBond_ne`: otherwise `X_VV` would be scalar, but its
  diagonal entries `|I ∩ J|` take the two values `a` and `a - 1`).
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Matrix Finset Polynomial
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.Rows.Finite

/-! ### Matrix entries of `e^∧_pq` -/

section Entries

variable {n d a : ℕ} (w : Fin n ≃ WIdx d a)

lemma wedgeE_apply (p q : Fin d) (x y : Fin n) :
    wedgeE w p q x y = if q ∈ (w y).1 ∧ p ∈ (w x).1 ∧ (w y).1.erase q = (w x).1.erase p
      then jsg (w x).1 p * jsg (w y).1 q else 0 := by
  unfold wedgeE
  rw [of_apply]
  change (fockCAR d).e p q (w x).1 (w y).1 = _
  rw [fockCAR_e_apply]

lemma jsg_ne_zero (J : Finset (Fin d)) (p : Fin d) : jsg J p ≠ 0 := by
  intro h
  have := jsg_mul_self J p
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- The diagonal entries of `e^∧_pq`, `p ≠ q`, vanish. -/
lemma wedgeE_apply_self {p q : Fin d} (hpq : p ≠ q) (x : Fin n) : wedgeE w p q x x = 0 := by
  rw [wedgeE_apply, if_neg]
  rintro ⟨_, hp, he⟩
  have : p ∈ (w x).1.erase q := Finset.mem_erase.mpr ⟨hpq, hp⟩
  rw [he] at this
  exact (Finset.notMem_erase p _) this

/-- Two distinct `a`-subsets of `Fin d`, for `1 ≤ a ≤ d - 1`. -/
lemma exists_wIdx_ne (ha : 1 ≤ a) (had : a + 1 ≤ d) : ∃ I J : WIdx d a, I ≠ J := by
  obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq
    (show a ≤ (Finset.univ : Finset (Fin d)).card by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨p, hp⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show I.card < (Finset.univ : Finset (Fin d)).card by
      rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hJ : (insert q (I.erase p)).card = a := by
    rw [Finset.card_insert_of_notMem (fun h => hq (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hp, hI]
    omega
  refine ⟨⟨I, hI⟩, ⟨insert q (I.erase p), hJ⟩, fun h => hq ?_⟩
  have := congrArg Subtype.val h
  simp only at this
  rw [this]; exact Finset.mem_insert_self _ _

include w in
lemma wedge_two_le (ha : 1 ≤ a) (had : a + 1 ≤ d) : 2 ≤ n := by
  obtain ⟨I, J, hIJ⟩ := exists_wIdx_ne ha had
  have h : 1 < Fintype.card (Fin n) :=
    Fintype.one_lt_card_iff.mpr ⟨w.symm I, w.symm J, fun h => hIJ (w.symm.injective h)⟩
  rw [Fintype.card_fin] at h
  omega

end Entries

/-! ### `wedgeOf` is a Lie algebra homomorphism -/

section Hom

variable {n d a : ℕ} (w : Fin n ≃ WIdx d a)

lemma wedgeOf_single' (p q : Fin d) : wedgeOf w (single p q 1) = wedgeE w p q := by
  unfold wedgeOf
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hr; simp [single_apply, Ne.symm hr]
    · simp
  · intro r _ hr
    apply Finset.sum_eq_zero; intro t _; simp [single_apply, Ne.symm hr]
  · simp

lemma wedgeOf_conjTranspose (M : Matrix (Fin d) (Fin d) ℂ) : (wedgeOf w M)ᴴ = wedgeOf w Mᴴ := by
  unfold wedgeOf
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum, conjTranspose_smul, wedgeE_conjTranspose, conjTranspose_apply]
  rw [Finset.sum_comm]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- `wedgeOf` is a Lie algebra homomorphism `𝔤𝔩(d) → 𝔤𝔩(∧^a ℂ^d)`. -/
lemma wedgeOf_comm (A B : Matrix (Fin d) (Fin d) ℂ) :
    wedgeOf w A * wedgeOf w B - wedgeOf w B * wedgeOf w A = wedgeOf w (A * B - B * A) := by
  have h : ∀ p q r t, ⁅wedgeE w p q, wedgeE w r t⁆
      = (if q = r then wedgeE w p t else 0) - (if t = p then wedgeE w r q else 0) :=
    fun p q r t => by rw [Ring.lie_def]; exact wedgeE_comm w p q r t
  have := (Kpz.Inputs.glAction (wedgeE w) h).map_lie A B
  simp only [Ring.lie_def] at this
  exact this.symm

end Hom

/-! ### Irreducibility of `∧^a ℂ^d` -/

section Irred

variable {n d a : ℕ} (w : Fin n ≃ WIdx d a)

/-- The commutant of all `e^∧_pq` on `∧^a ℂ^d` is `ℂ·1`. -/
theorem wedge_commutant (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ p q, M * wedgeE w p q = wedgeE w p q * M) : ∃ z : ℂ, M = z • 1 := by
  -- `M` commutes with the occupation numbers `e^∧_kk`, so it is diagonal
  have hoff : ∀ x x', x ≠ x' → M x x' = 0 := by
    intro x x' hxx
    have hne : (w x).1 ≠ (w x').1 := fun h => hxx (w.injective (Subtype.ext h))
    obtain ⟨k, hkI, hkK⟩ : ∃ k, k ∈ (w x).1 ∧ k ∉ (w x').1 := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_of_subset_of_card_le h (by rw [(w x).2, (w x').2]))
    have := congrFun (congrFun (hM k k) x) x'
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single x', Finset.sum_eq_single x]
      at this
    · rw [wedgeE_diag_apply, wedgeE_diag_apply] at this
      simpa [hkI, hkK] using this.symm
    · intro y _ hy; rw [wedgeE_diag_apply, if_neg (fun h => hy h.1.symm), zero_mul]
    · simp
    · intro y _ hy; rw [wedgeE_diag_apply, if_neg (fun h => hy h.1), mul_zero]
    · simp
  -- one step `I ↦ (I ∖ {q}) ∪ {p}` preserves the diagonal entry
  have hstep : ∀ (x' : Fin n) (p q : Fin d), p ∉ (w x').1 → q ∈ (w x').1 →
      ∀ x'' : Fin n, (w x'').1 = insert p ((w x').1.erase q) → M x'' x'' = M x' x' := by
    intro x' p q hp hq x'' hx''
    have hpq : p ≠ q := fun h => hp (h ▸ hq)
    have hxx : x'' ≠ x' := by
      intro h; rw [h] at hx''; exact hp (hx'' ▸ Finset.mem_insert_self _ _)
    have := congrFun (congrFun (hM p q) x'') x'
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single x'', Finset.sum_eq_single x']
      at this
    · have hE : wedgeE w p q x'' x' ≠ 0 := by
        rw [wedgeE_apply, if_pos]
        · exact mul_ne_zero (jsg_ne_zero _ _) (jsg_ne_zero _ _)
        · refine ⟨hq, by rw [hx'']; exact Finset.mem_insert_self _ _, ?_⟩
          rw [hx'', Finset.erase_insert (fun h => hp (Finset.mem_of_mem_erase h))]
      exact mul_right_cancel₀ hE (this.trans (mul_comm _ _))
    · intro y _ hy; rw [hoff y x' hy, mul_zero]
    · simp
    · intro y _ hy; rw [hoff x'' y (Ne.symm hy), zero_mul]
    · simp
  -- all diagonal entries agree, by induction on `|I ∖ J|`
  have hdiag : ∀ m, ∀ x x' : Fin n, ((w x).1 \ (w x').1).card = m → M x x = M x' x' := by
    intro m
    induction m with
    | zero =>
      intro x x' h
      have hsub : (w x).1 ⊆ (w x').1 :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)
      have heq : (w x).1 = (w x').1 :=
        Finset.eq_of_subset_of_card_le hsub (by rw [(w x).2, (w x').2])
      rw [w.injective (Subtype.ext heq)]
    | succ m ih =>
      intro x x' h
      obtain ⟨p, hp⟩ : ((w x).1 \ (w x').1).Nonempty := Finset.card_pos.mp (by omega)
      have hcard : ((w x').1 \ (w x).1).card = m + 1 := by
        rw [← h]; exact (Finset.card_sdiff_comm (by rw [(w x).2, (w x').2])).symm
      obtain ⟨q, hq⟩ : ((w x').1 \ (w x).1).Nonempty := Finset.card_pos.mp (by omega)
      have hp' := Finset.mem_sdiff.mp hp
      have hq' := Finset.mem_sdiff.mp hq
      have hK : (insert p ((w x').1.erase q)).card = a := by
        have h1 : 1 ≤ (w x').1.card := Finset.card_pos.mpr ⟨q, hq'.1⟩
        rw [Finset.card_insert_of_notMem (fun h => hp'.2 (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hq'.1, (w x').2]
        rw [(w x').2] at h1
        omega
      have hx'' : (w (w.symm ⟨_, hK⟩)).1 = insert p ((w x').1.erase q) := by simp
      have h1 : ((w x).1 \ (w (w.symm ⟨_, hK⟩)).1).card = m := by
        rw [hx'']
        have e : (w x).1 \ insert p ((w x').1.erase q) = ((w x).1 \ (w x').1).erase p := by
          ext r
          by_cases hr : r = q
          · subst hr; simp [hq'.2]
          · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hr, ne_eq,
              not_false_eq_true, true_and]
            tauto
        rw [e, Finset.card_erase_of_mem hp, h]
        rfl
      rw [ih x _ h1, hstep x' p q hp'.2 hq'.1 _ hx'']
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨x0⟩ := hn
    refine ⟨M x0 x0, ?_⟩
    ext x x'
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hxx : x = x'
    · subst hxx; rw [if_pos rfl, mul_one, hdiag _ x x0 rfl]
    · rw [if_neg hxx, mul_zero, hoff x x' hxx]
  · exact ⟨0, by ext x; exact absurd ⟨x⟩ hn⟩

end Irred

/-! ### Traces on `∧^a ℂ^d` -/

namespace WRel

variable {n d a : ℕ} (E : WRel (Matrix (Fin n) (Fin n) ℂ) d a)

lemma comm_diag (k p q : Fin d) :
    E.g k k * E.g p q - E.g p q * E.g k k
      = ((if k = p then 1 else 0) - (if q = k then 1 else 0) : ℂ) • E.g p q := by
  rw [E.comm k k p q]
  by_cases h1 : k = p <;> by_cases h2 : q = k
  · subst h1 h2; simp
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

/-- The weight relation: `[e_kk, e_pq e_rt]` is a multiple of `e_pq e_rt`, so its trace
`(δ_kp - δ_qk + δ_kr - δ_tk) Tr(e_pq e_rt)` vanishes. -/
lemma trace_wt (p q r t k : Fin d) :
    ((if k = p then 1 else 0) - (if q = k then 1 else 0) + (if k = r then 1 else 0)
      - (if t = k then 1 else 0) : ℂ) * trace (E.g p q * E.g r t) = 0 := by
  have h : E.g k k * (E.g p q * E.g r t) - (E.g p q * E.g r t) * E.g k k
      = ((if k = p then 1 else 0) - (if q = k then 1 else 0) + (if k = r then 1 else 0)
          - (if t = k then 1 else 0) : ℂ) • (E.g p q * E.g r t) := by
    have e1 : E.g k k * (E.g p q * E.g r t) - (E.g p q * E.g r t) * E.g k k
        = (E.g k k * E.g p q - E.g p q * E.g k k) * E.g r t
          + E.g p q * (E.g k k * E.g r t - E.g r t * E.g k k) := by noncomm_ring
    rw [e1, E.comm_diag, E.comm_diag, smul_mul_assoc, mul_smul_comm, ← add_smul]
    congr 1; ring
  have h2 := congrArg trace h
  rw [trace_sub, trace_mul_comm (E.g k k), sub_self, trace_smul, smul_eq_mul] at h2
  exact h2.symm

lemma trace_zero_of (p q r t : Fin d) (h1 : ¬(p = t ∧ q = r)) (h2 : ¬(p = q ∧ r = t)) :
    trace (E.g p q * E.g r t) = 0 := by
  by_cases hpq : p = q
  · subst hpq
    have hrt : r ≠ t := fun h => h2 ⟨rfl, h⟩
    have h := E.trace_wt p p r t r
    have hc : ((if r = p then 1 else 0) - (if p = r then 1 else 0) + (if r = r then 1 else 0)
        - (if t = r then 1 else 0) : ℂ) = 1 := by
      by_cases h' : r = p
      · subst h'; simp [Ne.symm hrt]
      · simp [h', Ne.symm h', Ne.symm hrt]
    rwa [hc, one_mul] at h
  · by_cases hpt : p = t
    · subst hpt
      have hqr : q ≠ r := fun h => h1 ⟨rfl, h⟩
      have h := E.trace_wt p q r p q
      have hc : ((if q = p then 1 else 0) - (if q = q then 1 else 0) + (if q = r then 1 else 0)
          - (if p = q then 1 else 0) : ℂ) = -1 := by
        simp [hpq, Ne.symm hpq, hqr]
      rw [hc, neg_one_mul, neg_eq_zero] at h
      exact h
    · have h := E.trace_wt p q r t p
      have hc : ((if p = p then 1 else 0) - (if q = p then 1 else 0) + (if p = r then 1 else 0)
          - (if t = p then 1 else 0) : ℂ) ≠ 0 := by
        by_cases hpr : p = r
        · subst hpr; simp [Ne.symm hpq, Ne.symm hpt]
        · simp [Ne.symm hpq, Ne.symm hpt, hpr]
      exact (mul_eq_zero.mp h).resolve_left hc

lemma diag_sq (p : Fin d) : E.g p p * E.g p p = E.g p p := by
  have h := E.anti p p p p
  simp only [if_true] at h
  have h2 : (2 : ℂ) • (E.g p p * E.g p p) = (2 : ℂ) • E.g p p := by
    rw [two_smul, two_smul]; exact h
  exact smul_right_injective _ (two_ne_zero) h2

lemma pair (p q : Fin d) (hpq : p ≠ q) : E.g p q * E.g q p = E.g p p - E.g q q * E.g p p := by
  have h := E.anti p q q p
  rw [if_pos rfl, if_neg (Ne.symm hpq), add_zero] at h
  exact eq_sub_of_add_eq h

lemma diag_swap (p r s : Fin d) (hpr : p ≠ r) (hps : p ≠ s) :
    trace (E.g p p * E.g r r) = trace (E.g p p * E.g s s) := by
  have h1 := E.comm r s s r
  rw [if_pos rfl, if_pos rfl] at h1
  have h2 := E.comm p p r s
  rw [if_neg hpr, if_neg (Ne.symm hps), sub_zero] at h2
  have h3 : trace (E.g p p * E.g r r) - trace (E.g p p * E.g s s)
      = trace (E.g p p * (E.g r s * E.g s r - E.g s r * E.g r s)) := by
    rw [h1, Matrix.mul_sub, trace_sub]
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_eq_zero.mp h2,
    trace_mul_cycle (E.g p p) (E.g s r) (E.g r s), sub_self] at h3
  exact sub_eq_zero.mp h3

/-- `β = Tr(e_00 e_11)`. -/
def tβ (hd : 2 ≤ d) : ℂ := trace (E.g ⟨0, by omega⟩ ⟨0, by omega⟩ * E.g ⟨1, by omega⟩ ⟨1, by omega⟩)

/-- `α = Tr(e_00) - Tr(e_00 e_11)`. -/
def tα (hd : 2 ≤ d) : ℂ := trace (E.g ⟨0, by omega⟩ ⟨0, by omega⟩) - E.tβ hd

lemma diag_off (hd : 2 ≤ d) (p r : Fin d) (hpr : p ≠ r) : trace (E.g p p * E.g r r) = E.tβ hd := by
  set i0 : Fin d := ⟨0, by omega⟩
  set i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  change _ = trace (E.g i0 i0 * E.g i1 i1)
  by_cases hp : p = i0
  · subst hp; exact E.diag_swap _ r i1 hpr h01
  · rw [E.diag_swap p r i0 hpr hp, trace_mul_comm]
    exact E.diag_swap i0 p i1 (Ne.symm hp) h01

/-- `Tr(e_pq e_rt) = α δ_pt δ_qr + β δ_pq δ_rt`. -/
theorem trace_gg (hd : 2 ≤ d) (p q r t : Fin d) :
    trace (E.g p q * E.g r t)
      = (if p = t ∧ q = r then E.tα hd else 0) + (if p = q ∧ r = t then E.tβ hd else 0) := by
  by_cases hA : p = q ∧ r = t
  · obtain ⟨h1, h2⟩ := hA
    subst h1 h2
    by_cases hpr : p = r
    · subst hpr
      simp only [and_self, if_true]
      rw [E.diag_sq, E.trace_diag_eq p ⟨0, by omega⟩, tα]
      ring
    · rw [if_neg (fun h => hpr h.1), if_pos ⟨rfl, rfl⟩, zero_add]
      exact E.diag_off hd p r hpr
  · by_cases hB : p = t ∧ q = r
    · obtain ⟨h1, h2⟩ := hB
      subst h1 h2
      have hpq : p ≠ q := fun h => hA ⟨h, h.symm⟩
      rw [if_pos ⟨rfl, rfl⟩, if_neg hA, add_zero, E.pair p q hpq, trace_sub,
        E.trace_diag_eq p ⟨0, by omega⟩, E.diag_off hd q p (Ne.symm hpq), tα]
    · rw [if_neg hB, if_neg hA, add_zero]
      exact E.trace_zero_of p q r t hB hA

end WRel

section Trace

variable {n d a : ℕ} (w : Fin n ≃ WIdx d a)

/-- `Tr_V(π_V(X) π_V(Y)) = α Tr(XY) + β Tr X Tr Y`. -/
theorem trace_wedgeOf_mul (hd : 2 ≤ d) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    trace (wedgeOf w X * wedgeOf w Y)
      = (wedgeRel w).tα hd * trace (X * Y) + (wedgeRel w).tβ hd * (trace X * trace Y) := by
  have h1 : wedgeOf w X * wedgeOf w Y
      = ∑ p, ∑ q, ∑ r, ∑ t, (X p q * Y r t) • ((wedgeRel w).g p q * (wedgeRel w).g r t) := by
    unfold wedgeOf
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_mul_smul_comm]; rfl
  rw [h1]
  simp only [trace_sum, trace_smul, smul_eq_mul, (wedgeRel w).trace_gg hd, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero, ite_and]
  congr 1
  · rw [trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single p]
      · simp; ring
      · intro t _ ht; simp [Ne.symm ht]
      · simp
    · intro r _ hr; apply Finset.sum_eq_zero; intro t _; simp [Ne.symm hr]
    · simp
  · rw [trace, trace, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single p]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · simp; ring
      · intro t _ ht; simp [Ne.symm ht]
      · simp
    · intro q _ hq; apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro t _
      simp [Ne.symm hq]
    · simp

lemma tα_real (hd : 2 ≤ d) : (((wedgeRel w).tα hd).re : ℂ) = (wedgeRel w).tα hd := by
  set i0 : Fin d := ⟨0, by omega⟩
  set i1 : Fin d := ⟨1, by omega⟩
  have hE : ∀ p, (wedgeE w p p)ᴴ = wedgeE w p p := fun p => wedgeE_conjTranspose w p p
  have e : (wedgeRel w).tα hd
      = trace (wedgeE w i0 i0 * wedgeE w i0 i0) - trace (wedgeE w i0 i0 * wedgeE w i1 i1) := by
    have hsq : wedgeE w i0 i0 * wedgeE w i0 i0 = wedgeE w i0 i0 := (wedgeRel w).diag_sq i0
    rw [hsq]; rfl
  rw [e, Complex.sub_re, Complex.ofReal_sub, trace_mul_re_of_herm (hE _) (hE _),
    trace_mul_re_of_herm (hE _) (hE _)]

end Trace

/-! ### The representation on `∧^a ℂ^d` -/

section Rep

variable {N n d a : ℕ} {𝔤 : LieAlg N} (w : Fin n ≃ WIdx d a) (D : Rep 𝔤 (Fin d))

/-- Irreducibility of `∧^a ℂ^d` under the `π_V(t^b)`. -/
theorem wedge_irred (hd : 2 ≤ d) (hD : IsDefiningRep D) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ b, M * wedgeOf w (D.T b) = wedgeOf w (D.T b) * M) : ∃ z : ℂ, M = z • 1 := by
  have hT := hD.isSuBasis
  have hA : ∀ A : Matrix (Fin d) (Fin d) ℂ, M * wedgeOf w A = wedgeOf w A * M := by
    intro A
    rw [hT.complete_one (by omega) A, wedgeOf_add, wedgeOf_sum, wedgeOf_smul, wedgeOf_one]
    simp only [wedgeOf_smul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, hM, Matrix.mul_one, Matrix.one_mul]
  exact wedge_commutant w M fun p q => by rw [← wedgeOf_single' w p q]; exact hA _

/-- The representation `T b = π_V(t^b) = wedgeOf w (D.T b)` of `𝔤` on `V = ∧^a ℂ^d`. -/
def wedgeRep (hd : 2 ≤ d) (hD : IsDefiningRep D) : Rep 𝔤 (Fin n) where
  T b := wedgeOf w (D.T b)
  herm b := by rw [wedgeOf_conjTranspose, D.herm]
  comm b c := by
    rw [wedgeOf_comm, D.comm, wedgeOf_smul, wedgeOf_sum]
    simp_rw [wedgeOf_smul]
  irred := wedge_irred w D hd hD
  cT := ((wedgeRel w).tα hd).re / (2 * n)
  trace_orth b c := by
    unfold ntr
    rw [trace_wedgeOf_mul w hd, hD.1 b, hD.1 c, hD.2.1 b c, Fintype.card_fin, mul_zero,
      mul_zero, add_zero]
    split_ifs
    · push_cast
      rw [tα_real]
      ring
    · ring

lemma wedgeRep_T (hd : 2 ≤ d) (hD : IsDefiningRep D) (b : Fin N) :
    (wedgeRep w D hd hD).T b = wedgeOf w (D.T b) := rfl

end Rep

/-! ### The bond `h^{(a)}` -/

section Bond

variable {n d a : ℕ} (w : Fin n ≃ WIdx d a)

lemma transpose_aeval {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) (p : ℂ[X]) :
    (aeval X p)ᵀ = aeval Xᵀ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, transpose_add, hp, hq]
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, transpose_mul, transpose_pow,
      Matrix.algebraMap_eq_diagonal, diagonal_transpose, ← Matrix.algebraMap_eq_diagonal]
    exact (Algebra.commutes _ _).symm

lemma wedgeXX_transpose : (wedgeXX w)ᵀ = wedgeXX w := by
  calc (wedgeXX w)ᵀ = ((wedgeXX w)ᵀ.map star).map star := by ext; simp
    _ = (wedgeXX w)ᴴ.map star := rfl
    _ = (wedgeXX w).map star := by rw [wedgeXX_conjTranspose]
    _ = wedgeXX w := wedgeXX_map_star w

lemma wedgeBond_transpose : (wedgeBond w)ᵀ = wedgeBond w := by
  rw [wedgeBond_eq, transpose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transpose_smul, spP, transpose_aeval, wedgeXX_transpose]

/-- `h^{(a)}` is Hermitian. -/
lemma wedgeBond_herm (had : a ≤ d) : (wedgeBond w)ᴴ = wedgeBond w := by
  calc (wedgeBond w)ᴴ = (wedgeBond w)ᵀ.map star := rfl
    _ = ((wedgeBond w).map star)ᵀ := transpose_map
    _ = wedgeBond w := by rw [wedgeBond_map_star w had, wedgeBond_transpose]

/-- `h^{(a)}` commutes with the diagonal action `π_V(x) ⊗ 1 + 1 ⊗ π_V(x)` of every `x`. -/
lemma wedgeBond_comm_wedgeOf (M : Matrix (Fin d) (Fin d) ℂ) :
    Commute (wedgeBond w) (wedgeOf w M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
      + (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ wedgeOf w M) := by
  have e : wedgeOf w M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
      + (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ wedgeOf w M
      = ∑ p, ∑ q, M p q • ((wE1 w).g p q + (wE2 w).g p q) := by
    change Kpz.CurrentBound.auxHom (Fin n) (Fin n) (wedgeOf w M)
      + Kpz.CurrentBound.siteHom (Fin n) (Fin n) (wedgeOf w M) = _
    simp only [wedgeOf, map_sum, map_smul, WRel.map_g, smul_add, Finset.sum_add_distrib]
    rfl
  rw [e]
  exact Commute.sum_right _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ =>
    (wedgeBond_comm_diag w p q).smul_right _

lemma swapM_comm_wedgeXX : Commute (swapM : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (wedgeXX w) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [swapM_mul_apply, mul_swapM_apply]
  simp only [wedgeXX, Matrix.sum_apply, kronecker_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_comm _ _

/-- `h^{(a)}` is swap-symmetric. -/
lemma wedgeBond_swap : swapM * wedgeBond w * swapM = wedgeBond w := by
  have hc : Commute (swapM : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (wedgeBond w) := by
    rw [wedgeBond_eq]
    exact Commute.sum_right _ _ _ fun j _ =>
      (commute_spP (swapM_comm_wedgeXX w) _ _ j).smul_right _
  rw [hc.eq, Matrix.mul_assoc, swapM_mul_swapM, Matrix.mul_one]

/-- The diagonal entry of `X_VV` at `e_I ⊗ e_J` is `|I ∩ J|`. -/
lemma wedgeXX_apply_diag (x x' : Fin n) :
    wedgeXX w (x, x') (x, x') = (((w x).1 ∩ (w x').1).card : ℂ) := by
  simp only [wedgeXX, Matrix.sum_apply, kronecker_apply]
  have h : ∀ p, ∑ q, wedgeE w p q x x * wedgeE w q p x' x'
      = if p ∈ (w x).1 ∩ (w x').1 then 1 else 0 := by
    intro p
    rw [Finset.sum_eq_single p]
    · simp only [wedgeE_diag_apply, Finset.mem_inter, true_and]
      by_cases h1 : p ∈ (w x).1 <;> by_cases h2 : p ∈ (w x').1 <;> simp [h1, h2]
    · intro q _ hq; rw [wedgeE_apply_self w (Ne.symm hq), zero_mul]
    · simp
  simp_rw [h]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- `X_VV` is not a multiple of the identity (`1 ≤ a ≤ d - 1`). -/
lemma wedgeXX_ne_smul (ha : 1 ≤ a) (had : a + 1 ≤ d) (θ : ℂ) : wedgeXX w ≠ θ • 1 := by
  intro hX
  obtain ⟨I, J, hIJ⟩ := exists_wIdx_ne ha had
  have h1 := wedgeXX_apply_diag w (w.symm I) (w.symm I)
  have h2 := wedgeXX_apply_diag w (w.symm I) (w.symm J)
  rw [hX] at h1 h2
  simp only [Matrix.smul_apply, Matrix.one_apply, if_true, smul_eq_mul, mul_one,
    Equiv.apply_symm_apply, Finset.inter_self, I.2] at h1 h2
  rw [h1] at h2
  have hc : (I.1 ∩ J.1).card = I.1.card := by rw [I.2]; exact_mod_cast h2.symm
  have hsub : I.1 ⊆ J.1 := by
    have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq hc.symm)
    rw [← this]; exact Finset.inter_subset_right
  exact hIJ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2])))

lemma wedgeEta_injective : Function.Injective (wedgeEta : ℕ → ℂ) := by
  have hmono : StrictMono harmonic := strictMono_nat_of_lt_succ fun k => by
    rw [harmonic_succ]; exact lt_add_of_pos_right _ (by positivity)
  intro j k h
  unfold wedgeEta at h
  have h' : ((harmonic j : ℚ) : ℂ) = ((harmonic k : ℚ) : ℂ) := by linear_combination h / (-2)
  exact hmono.injective (Rat.cast_injective h')

/-- `h^{(a)}` is not a multiple of the identity (`1 ≤ a ≤ d - 1`). -/
lemma wedgeBond_ne (ha : 1 ≤ a) (had : a + 1 ≤ d) (z : ℂ) : wedgeBond w ≠ z • 1 := by
  intro hz
  have hS := wedge_spec w (show a ≤ d by omega)
  rw [wedgeBond_eq] at hz
  set s := range (wedgeM d a + 1)
  have hk : ∀ k ∈ s, (wedgeEta k - z) • spP s (wedgeNodes a) (wedgeXX w) k = 0 := by
    intro k hk
    have h := congrArg (· * spP s (wedgeNodes a) (wedgeXX w) k) hz
    rw [Finset.sum_mul] at h
    simp_rw [smul_mul_assoc, hS.mul hk, smul_ite, smul_zero] at h
    rw [Finset.sum_ite_eq' s k, if_pos hk, Matrix.one_mul] at h
    rw [sub_smul, h, sub_self]
  by_cases hex : ∃ k ∈ s, wedgeEta k = z
  · obtain ⟨k0, hk0, hz0⟩ := hex
    have hP : ∀ j ∈ s, j ≠ k0 → spP s (wedgeNodes a) (wedgeXX w) j = 0 := by
      intro j hj hjk
      refine (smul_eq_zero.mp (hk j hj)).resolve_left ?_
      rw [← hz0]
      exact sub_ne_zero.mpr fun h => hjk (wedgeEta_injective h)
    have h1 : spP s (wedgeNodes a) (wedgeXX w) k0 = 1 := by
      rw [← hS.sum, Finset.sum_eq_single k0 (fun j hj hjk => hP j hj hjk)
        (fun h => absurd hk0 h)]
    apply wedgeXX_ne_smul w ha had (wedgeNodes a k0)
    calc wedgeXX w = wedgeXX w * spP s (wedgeNodes a) (wedgeXX w) k0 := by
          rw [h1, Matrix.mul_one]
      _ = wedgeNodes a k0 • spP s (wedgeNodes a) (wedgeXX w) k0 := hS.eig hk0
      _ = wedgeNodes a k0 • 1 := by rw [h1]
  · push Not at hex
    have hP : ∀ j ∈ s, spP s (wedgeNodes a) (wedgeXX w) j = 0 := fun j hj =>
      (smul_eq_zero.mp (hk j hj)).resolve_left (sub_ne_zero.mpr (hex j hj))
    have h1 : (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) = 0 := by
      rw [← hS.sum]; exact Finset.sum_eq_zero hP
    obtain ⟨I, -, -⟩ := exists_wIdx_ne ha had
    have := congrFun (congrFun h1 (w.symm I, w.symm I)) (w.symm I, w.symm I)
    simp at this

end Bond

/-! ### The setting -/

section Setting

variable {N n d a : ℕ} {𝔤 : LieAlg N} (w : Fin n ≃ WIdx d a) (D : Rep 𝔤 (Fin d))

/-- The exterior-power setting of sec:wedge: `V = ∧^a ℂ^d` with
`T b = π_V(t^b)` and the bond `h^{(a)}` of eq:wedge-bond. -/
def wedgeSetting (hd : 2 ≤ d) (ha : 1 ≤ a) (had : a + 1 ≤ d) (hD : IsDefiningRep D) :
    Setting N n where
  𝔤 := 𝔤
  V := wedgeRep w D hd hD
  two_le := wedge_two_le w ha had
  h := wedgeBond w
  h_herm := wedgeBond_herm w (by omega)
  h_inv b := (wedgeBond_comm_wedgeOf w (D.T b)).eq
  h_swap := wedgeBond_swap w
  h_ne := wedgeBond_ne w ha had

end Setting

end Kpz.LaxFamily
