import Kpz.LaxFamily.Fock
import Kpz.Rows.Finite.Interchange

/-!
# `𝔤𝔩(d)` calculus for exterior-power sites

Identities in an abstract algebra used in sec:wedge. Pairings are written with Part I's
`Kpz.Rows.Finite.icOm g h = Σ_ab g_ab h_ba`; for instance `X^{𝔤𝔩} = icOm G e = Σ_pq G_pq e_qp`.

* `WRel`: generators `e_pq` with the `𝔤𝔩(d)` relations, the quadratic relation
  `e_qp e_tr + e_tp e_qr = δ_pt e_qr + δ_pq e_tr` and `Σ_p e_pp = a` (the relations of
  `∧^a ℂ^d`, `wedgeRel`).
* `icOm_comm_icOm`: for two mutually commuting families `g`, `h` and a third family `e` commuting
  with both, with `g` and `e` satisfying the `𝔤𝔩(d)` relations,
  `[icOm g e, icOm h e] = [icOm g h, icOm g e]`. This is the identity `[X_A, X_B] = [Ω, X_A]` of
  the proof of lem:interchange (as used in the proof of lem:wedge-interchange; there `g, h` are two auxiliary spaces and `e` the
  site), and also `[X_1, X_2] = [X_VV, X_1]` for one auxiliary space and two sites (used for
  lem:wedge-sutherland).
* `wsq`: lem:wedge-basic(i) in algebraic form: for `G` with the relations of
  `Sym^s ℂ^d` (`Kpz.Lax.GlRel`) and `e` with those of `∧^a ℂ^d`, commuting,
  `X² = (s - a) X + s a` for `X = Σ_pq G_pq e_qp`. So `X` has the eigenvalues `s` and `-a`; the
  manuscript obtains this from Pieri's rule for vertical strips, here it follows from the
  quadratic relations of both factors.
* `wcas`: `Σ_pq e_pq e_qp = a(d + 1 - a)` (the `𝔤𝔩(d)` Casimir of `∧^a ℂ^d`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.Rows.Finite

/-- Generators with the relations of `∧^a ℂ^d`. -/
structure WRel (A : Type*) [Ring A] [Algebra ℂ A] (d a : ℕ) where
  g : Fin d → Fin d → A
  comm : ∀ p q r t, g p q * g r t - g r t * g p q
      = (if q = r then g p t else 0) - (if t = p then g r q else 0)
  anti : ∀ q p t r, g q p * g t r + g t p * g q r
      = (if p = t then g q r else 0) + (if p = q then g t r else 0)
  tr : ∑ p, g p p = (a : ℂ) • (1 : A)

namespace WRel

variable {A : Type*} [Ring A] [Algebra ℂ A] {d a : ℕ} (E : WRel A d a)

/-- The image under an algebra homomorphism. -/
def map {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) : WRel B d a where
  g p q := f (E.g p q)
  comm p q r t := by
    rw [← map_mul, ← map_mul, ← map_sub, E.comm]; split_ifs <;> simp
  anti q p t r := by
    rw [← map_mul, ← map_mul, ← map_add, E.anti]; split_ifs <;> simp
  tr := by rw [← map_sum, E.tr, map_smul, map_one]

lemma map_g {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (p q : Fin d) :
    (E.map f).g p q = f (E.g p q) := rfl

/-- `Σ_r e_rp e_qr = δ_pq a + (1 - a) e_qp`. -/
lemma sum_rp_qr (p q : Fin d) :
    ∑ r, E.g r p * E.g q r = (if p = q then (a : ℂ) • (1 : A) else 0) + E.g q p - (a : ℂ) • E.g q p := by
  have h : ∀ r, E.g r p * E.g q r
      = (if p = q then E.g r r else 0) + (if p = r then E.g q r else 0) - E.g q p * E.g r r := by
    intro r; rw [← E.anti r p q r]; abel
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, E.tr, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, mul_smul_comm, mul_one]
  congr 2
  split_ifs with hpq
  · rw [E.tr]
  · simp

/-- `Σ_pq e_pq e_qp = a(d + 1 - a)`: the `𝔤𝔩(d)` Casimir of `∧^a ℂ^d`. -/
lemma wcas : icCas E.g = ((a : ℂ) * ((d : ℂ) + 1 - a)) • (1 : A) := by
  unfold icCas
  have h : ∀ p q, E.g p q * E.g q p
      = E.g p p + (if q = p then E.g q p else 0) - E.g q q * E.g p p := by
    intro p q
    have := E.anti p q q p
    rw [if_pos rfl] at this
    rw [← this]; abel
  simp_rw [h]
  have h2 : ∀ p, ∑ q, (E.g p p + (if q = p then E.g q p else 0) - E.g q q * E.g p p)
      = ((d : ℂ) + 1 - a) • E.g p p := by
    intro p
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, E.tr, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_mul_assoc, one_mul]
    rw [← Nat.cast_smul_eq_nsmul ℂ]; module
  simp_rw [h2]
  rw [← Finset.smul_sum, E.tr, smul_smul]
  congr 1; ring

lemma g_mul_self (p : Fin d) : E.g p p * E.g p p = E.g p p := by
  have h := E.anti p p p p
  simp only [if_true] at h
  have h2 : (2 : ℂ) • (E.g p p * E.g p p) = (2 : ℂ) • E.g p p := by
    rw [two_smul, two_smul, h]
  exact smul_right_injective A (two_ne_zero) h2

end WRel

/-! ### The commutator identity `[X_A, X_B] = [Ω, X_A]` -/

section Pair

variable {A : Type*} [Ring A] [Algebra ℂ A] {d : ℕ}

/-- The `𝔤𝔩(d)` commutation relations for a family `g`. -/
def GlComm (g : Fin d → Fin d → A) : Prop :=
  ∀ p q r t, g p q * g r t - g r t * g p q
    = (if q = r then g p t else 0) - (if t = p then g r q else 0)

lemma GlRel.glComm {s : ℕ} (L : GlRel A d s) : GlComm L.g := L.comm

lemma WRel.glComm {a : ℕ} (E : WRel A d a) : GlComm E.g := E.comm

lemma sum4_mul (f g : Fin d → Fin d → A) :
    (∑ p, ∑ q, f p q) * (∑ r, ∑ t, g r t) = ∑ p, ∑ q, ∑ r, ∑ t, f p q * g r t := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]

lemma sum4_swap (F : Fin d → Fin d → Fin d → Fin d → A) :
    ∑ p, ∑ q, ∑ r, ∑ t, F p q r t = ∑ r, ∑ t, ∑ p, ∑ q, F p q r t := by
  calc _ = ∑ p, ∑ r, ∑ q, ∑ t, F p q r t := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ q, ∑ t, F p q r t := Finset.sum_comm
    _ = ∑ r, ∑ p, ∑ t, ∑ q, F p q r t :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- `[X_A, X_B] = [Ω, X_A]` with `X_A = icOm g e`, `X_B = icOm h e`, `Ω = icOm g h`. -/
lemma icOm_comm_icOm {g h e : Fin d → Fin d → A} (hg : GlComm g) (he : GlComm e)
    (cgh : ∀ a b c f, Commute (g a b) (h c f)) (cge : ∀ a b c f, Commute (g a b) (e c f))
    (che : ∀ a b c f, Commute (h a b) (e c f)) :
    icOm g e * icOm h e - icOm h e * icOm g e = icOm g h * icOm g e - icOm g e * icOm g h := by
  have hg' : ∀ p q r t, g p q * g r t - g r t * g p q
      = (if q = r then g p t else 0) - (if t = p then g r q else 0) := hg
  have he' : ∀ p q r t, e p q * e r t - e r t * e p q
      = (if q = r then e p t else 0) - (if t = p then e r q else 0) := he
  have L1 : icOm g e * icOm h e
      = ∑ p, ∑ q, ∑ r, ∑ t, g p q * h r t * (e q p * e t r) := by
    unfold icOm; rw [sum4_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    calc g p q * e q p * (h r t * e t r) = g p q * (e q p * h r t) * e t r := by noncomm_ring
      _ = g p q * (h r t * e q p) * e t r := by rw [← (che r t q p).eq]
      _ = _ := by noncomm_ring
  have L2 : icOm h e * icOm g e
      = ∑ p, ∑ q, ∑ r, ∑ t, g p q * h r t * (e t r * e q p) := by
    unfold icOm; rw [sum4_mul, sum4_swap]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    calc h r t * e t r * (g p q * e q p) = h r t * (e t r * g p q) * e q p := by noncomm_ring
      _ = h r t * (g p q * e t r) * e q p := by rw [(cge p q t r).eq]
      _ = (h r t * g p q) * e t r * e q p := by noncomm_ring
      _ = (g p q * h r t) * e t r * e q p := by rw [(cgh p q r t).eq]
      _ = _ := by noncomm_ring
  have L : icOm g e * icOm h e - icOm h e * icOm g e
      = ∑ p, ∑ q, ∑ r, g p q * h r p * e q r - ∑ p, ∑ q, ∑ t, g p q * h q t * e t p := by
    rw [L1, L2]
    simp only [← Finset.sum_sub_distrib]
    have e1 : ∀ p q r t, g p q * h r t * (e q p * e t r) - g p q * h r t * (e t r * e q p)
        = (if p = t then g p q * h r t * e q r else 0)
          - (if r = q then g p q * h r t * e t p else 0) := by
      intro p q r t; rw [← mul_sub, he' q p t r]; split_ifs <;> simp [mul_sub]
    simp only [e1, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_ite_eq]; simp
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_ite_eq']; simp
  have R1 : icOm g h * icOm g e = ∑ a, ∑ b, ∑ p, ∑ q, g a b * g p q * (h b a * e q p) := by
    unfold icOm; rw [sum4_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    calc g a b * h b a * (g p q * e q p) = g a b * (h b a * g p q) * e q p := by noncomm_ring
      _ = g a b * (g p q * h b a) * e q p := by rw [(cgh p q b a).eq]
      _ = _ := by noncomm_ring
  have R2 : icOm g e * icOm g h = ∑ a, ∑ b, ∑ p, ∑ q, g p q * g a b * (h b a * e q p) := by
    unfold icOm; rw [sum4_mul, sum4_swap]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hc := ((cge a b q p).mul_left (che b a q p)).eq
    calc g p q * e q p * (g a b * h b a) = g p q * (e q p * (g a b * h b a)) := by noncomm_ring
      _ = g p q * ((g a b * h b a) * e q p) := by rw [← hc]
      _ = _ := by noncomm_ring
  have R : icOm g h * icOm g e - icOm g e * icOm g h
      = ∑ a, ∑ p, ∑ q, g a q * h p a * e q p - ∑ b, ∑ p, ∑ q, g p b * h b q * e q p := by
    rw [R1, R2]
    simp only [← Finset.sum_sub_distrib]
    have e1 : ∀ a b p q, g a b * g p q * (h b a * e q p) - g p q * g a b * (h b a * e q p)
        = (if b = p then g a q * h b a * e q p else 0)
          - (if q = a then g p b * h b a * e q p else 0) := by
      intro a b p q; rw [← sub_mul, hg' a b p q]; split_ifs <;> simp [sub_mul, mul_assoc]
    simp only [e1, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_ite_eq']; simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_ite_eq]; simp
  rw [L, R]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

end Pair

/-! ### lem:wedge-basic(i): `X² = (s - a)X + sa` -/

section Square

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s a : ℕ}

/-- `X = Σ_pq G_pq e_qp` satisfies `X² = (s - a)X + sa` (lem:wedge-basic(i)). -/
lemma wsq (L : GlRel A d s) (E : WRel A d a) (c : ∀ p q r t, Commute (L.g p q) (E.g r t)) :
    icOm L.g E.g * icOm L.g E.g
      = ((s : ℂ) - a) • icOm L.g E.g + ((s : ℂ) * a) • (1 : A) := by
  set X := icOm L.g E.g with hX
  -- X² as a quadruple sum
  have h0 : X * X = ∑ p, ∑ q, ∑ r, ∑ t, L.g p q * L.g r t * (E.g q p * E.g t r) := by
    rw [hX]; unfold icOm; rw [sum4_mul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc, ← mul_assoc (E.g q p), ← (c r t q p).eq]; simp only [mul_assoc]
  have hanti : ∀ q p t r, E.g q p * E.g t r
      = (if p = t then E.g q r else 0) + (if p = q then E.g t r else 0) - E.g t p * E.g q r := by
    intro q p t r; rw [← E.anti]; abel
  -- the three pieces
  have T1 : ∑ p, ∑ q, ∑ r, ∑ t, L.g p q * L.g r t * (if p = t then E.g q r else 0)
      = ((s : ℂ) - 1) • X + ((s : ℂ) * a) • (1 : A) := by
    have e1 : ∀ p q r, ∑ t, L.g p q * L.g r t * (if p = t then E.g q r else 0)
        = L.g p q * L.g r p * E.g q r := by
      intro p q r; simp only [mul_ite, mul_zero]; rw [Finset.sum_ite_eq]; simp
    simp_rw [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ q, ∑ p, ∑ r, L.g p q * L.g r p * E.g q r
        = ∑ r, (((s : ℂ) - 1) • L.g r q + if q = r then (s : ℂ) • (1 : A) else 0) * E.g q r := by
      intro q
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← L.sum_g_g q r, Finset.sum_mul]
    simp_rw [e2, add_mul, ite_mul, zero_mul, smul_mul_assoc, one_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.smul_sum, E.tr, smul_smul]
    rw [hX]; unfold icOm
    rw [Finset.sum_comm]
  have T2 : ∑ p, ∑ q, ∑ r, ∑ t, L.g p q * L.g r t * (if p = q then E.g t r else 0)
      = (s : ℂ) • X := by
    have e1 : ∀ p, ∑ q, ∑ r, ∑ t, L.g p q * L.g r t * (if p = q then E.g t r else 0)
        = L.g p p * X := by
      intro p
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_eq_single p]
      · simp only [if_true]; rw [hX]; unfold icOm; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; simp [mul_assoc]
      · intro q _ hq; simp [Ne.symm hq]
      · simp
    simp_rw [e1]
    rw [← Finset.sum_mul, L.tr, smul_mul_assoc, one_mul]
  have T3 : ∑ p, ∑ q, ∑ r, ∑ t, L.g p q * L.g r t * (E.g t p * E.g q r)
      = X * X + (a : ℂ) • X - (((s : ℂ) * a) • (1 : A) + (1 - (a : ℂ)) • X) := by
    have A1 : ∑ p, ∑ q, ∑ r, ∑ t, L.g p t * L.g r q * (E.g t p * E.g q r) = X * X := by
      rw [hX]; unfold icOm; rw [sum4_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hrev : ∀ (G : Fin d → Fin d → Fin d → A),
          ∑ q, ∑ r, ∑ t, G q r t = ∑ t, ∑ r, ∑ q, G q r t := by
        intro G
        calc ∑ q, ∑ r, ∑ t, G q r t = ∑ r, ∑ q, ∑ t, G q r t := Finset.sum_comm
          _ = ∑ r, ∑ t, ∑ q, G q r t := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hrev]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun q _ => ?_
      calc L.g p t * L.g r q * (E.g t p * E.g q r)
          = L.g p t * (L.g r q * E.g t p) * E.g q r := by noncomm_ring
        _ = L.g p t * (E.g t p * L.g r q) * E.g q r := by rw [(c r q t p).eq]
        _ = _ := by noncomm_ring
    have A2 : ∑ p, ∑ q, ∑ r, ∑ t, (if q = r then L.g p t * (E.g t p * E.g q r) else 0)
        = (a : ℂ) • X := by
      have h1 : ∀ p q, ∑ r, ∑ t, (if q = r then L.g p t * (E.g t p * E.g q r) else 0)
          = (∑ t, L.g p t * E.g t p) * E.g q q := by
        intro p q
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_ite_eq]; simp [mul_assoc]
      have h2 : ∀ p, ∑ q, (∑ t, L.g p t * E.g t p) * E.g q q
          = (a : ℂ) • ∑ t, L.g p t * E.g t p := by
        intro p; rw [← Finset.mul_sum, E.tr, mul_smul_comm, mul_one]
      simp only [h1, h2]
      rw [← Finset.smul_sum, hX]; rfl
    have A3 : ∑ p, ∑ q, ∑ r, ∑ t, (if t = r then L.g p q * (E.g t p * E.g q r) else 0)
        = ((s : ℂ) * a) • (1 : A) + (1 - (a : ℂ)) • X := by
      have h1 : ∀ p q, ∑ r, ∑ t, (if t = r then L.g p q * (E.g t p * E.g q r) else 0)
          = (if p = q then (a : ℂ) • L.g p q else 0) + (1 - (a : ℂ)) • (L.g p q * E.g q p) := by
        intro p q
        have e : ∑ r, ∑ t, (if t = r then L.g p q * (E.g t p * E.g q r) else 0)
            = L.g p q * ∑ r, E.g r p * E.g q r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_ite_eq']; simp
        rw [e, E.sum_rp_qr p q]
        split_ifs <;> simp only [mul_add, mul_sub, mul_smul_comm, mul_one, mul_zero, zero_add,
          sub_smul, one_smul] <;> abel
      simp only [h1, Finset.sum_add_distrib]
      have h3 : ∑ p, ∑ q, (if p = q then (a : ℂ) • L.g p q else 0) = ((s : ℂ) * a) • (1 : A) := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [← Finset.smul_sum, L.tr, smul_smul, mul_comm]
      have h4 : ∑ p, ∑ q, (1 - (a : ℂ)) • (L.g p q * E.g q p) = (1 - (a : ℂ)) • X := by
        simp only [← Finset.smul_sum]; rfl
      rw [h3, h4]
    have hr : ∀ p q r t, L.g p q * L.g r t = L.g p t * L.g r q
        + (if q = r then L.g p t else 0) - (if t = r then L.g p q else 0) := by
      intro p q r t; have h := L.rank1 p q r t; rw [sub_eq_iff_eq_add] at h; rw [h]; abel
    have e1 : ∀ p q r t, L.g p q * L.g r t * (E.g t p * E.g q r)
        = L.g p t * L.g r q * (E.g t p * E.g q r)
          + (if q = r then L.g p t * (E.g t p * E.g q r) else 0)
          - (if t = r then L.g p q * (E.g t p * E.g q r) else 0) := by
      intro p q r t; rw [hr p q r t]; split_ifs <;> simp [add_mul, sub_mul]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => e1 p q r t]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [A1, A2, A3]
  have hsum : X * X = (((s : ℂ) - 1) • X + ((s : ℂ) * a) • (1 : A)) + (s : ℂ) • X
      - (X * X + (a : ℂ) • X - (((s : ℂ) * a) • (1 : A) + (1 - (a : ℂ)) • X)) := by
    rw [← T1, ← T2, ← T3, h0]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hanti, mul_sub, mul_add]
  have h2 : (2 : ℂ) • (X * X) = (2 : ℂ) • (((s : ℂ) - a) • X + ((s : ℂ) * a) • (1 : A)) := by
    have : (2 : ℂ) • (X * X) = X * X + X * X := two_smul ℂ _
    rw [this]
    nth_rw 1 [hsum]
    module
  exact smul_right_injective A two_ne_zero h2

end Square

/-! ### The relations of `∧^a ℂ^d` -/

/-- The generators `e^∧_pq` of `∧^a ℂ^d` (`wedgeE`) satisfy the relations `WRel`. -/
def wedgeRel {n d a : ℕ} (w : Fin n ≃ WIdx d a) : WRel (Matrix (Fin n) (Fin n) ℂ) d a where
  g := wedgeE w
  comm := wedgeE_comm w
  anti := wedgeE_anti w
  tr := wedgeE_tr w

end Kpz.LaxFamily
