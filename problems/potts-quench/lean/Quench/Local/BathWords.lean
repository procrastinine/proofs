module

public import Quench.Local.ProbeEdges

/-!
# Ordered bath words from population measurements

Three levels suffice to multiply accessible environment variables in an
arbitrary order. A two-level spin still recovers all powers of its one
environment difference.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open Matrix
namespace Control

variable {C A B : Type*} [Fintype C] [DecidableEq C]
    [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    {H : Blocks C A} {K : Blocks C B} {a a' : A} {b b' : B} {i j k : C}

/-- Any three different levels suffice, regardless of how many others there are. -/
structure Triple (C : Type*) where
  p : C
  q : C
  r : C
  pq : p ≠ q
  qr : q ≠ r
  pr : p ≠ r

omit [Fintype C] in
theorem single_sub {T : Type*} [Ring T] (i j : C) (x y : T) :
    single i j (x-y) = single i j x - single i j y := by
  ext r s
  simp only [Matrix.single_apply, Matrix.sub_apply]
  split <;> simp

theorem Access.sub (h : Access H K a b) (k : Access H K a' b') :
    Access H K (a - a') (b - b') := by
  intro i j hij
  rw [single_sub, single_sub]
  exact (h i j hij).sub (k i j hij)

theorem Access.mul (h : Access H K a b) (k : Access H K a' b') (t : Triple C)
    (hu : Access H K 1 1) : Access H K (a * a') (b * b') :=
  ((h _ _ t.pq).chain (k _ _ t.qr) t.pr).spread hu

theorem Access.commutator (h : Access H K a b) (t : Triple C) (hc : Connected H K)
    (i : C) : Access H K (comm (H i i) a) (comm (K i i) b) := by
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by
    by_cases hp : i = t.p
    · exact ⟨t.q, hp.symm ▸ t.pq⟩
    exact ⟨t.p, hp⟩
  have hd := (h.drift hc.units hij).sub (h.mul (hc.difference i j) t hc.units)
  simpa only [comm, mul_sub, sub_sub_sub_cancel_right] using hd

/-- All iterated commutators with the Hamiltonian of the pinned environment. -/
def bath (H : Blocks C A) (p : C) : C × ℕ → A :=
  fun ik => (comm (H p p))^[ik.2] (H ik.1 ik.1 - H p p)

theorem Connected.bath (h : Connected H K) (t : Triple C) (p : C) (s : C × ℕ) :
    Access H K (Control.bath H p s) (Control.bath K p s) := by
  obtain ⟨i, n⟩ := s
  induction n with
  | zero => exact h.difference i p
  | succ n ih =>
    simp only [Control.bath, Function.iterate_succ_apply'] at *
    exact ih.commutator t h p

theorem Connected.words (h : Connected H K) (t : Triple C)
    {I : Type*} {X : I → A} {Y : I → B} (hw : ∀ i, Access H K (X i) (Y i)) (l : List I) :
    Access H K (gap X l) (gap Y l) := by
  induction l with
  | nil => exact h.units
  | cons i l ih => exact (hw i).mul ih t h.units

/-- Evaluation against an environment state pinned to one level. -/
def pin (p : C) (σ : A →ₗ[ℂ] ℂ) : Blocks C A →ₗ[ℂ] ℂ where
  toFun x := σ (x p p)
  map_add' x y := by simp
  map_smul' r x := by simp

theorem Access.read (h : Access H K a b) (hc : Connected H K) {r : ℂ} (hr : r ≠ 0)
    {σ : A →ₗ[ℂ] ℂ} {τ : B →ₗ[ℂ] ℂ}
    (he : Readings H K r (pin i σ) (pin i τ)) (hij : i ≠ j) : σ a = τ b := by
  have hv := (h i j hij).balance (hc.units j i hij.symm)
  simpa [pin, Matrix.single_apply, hij.symm] using hv.evaluate hr he

/-- The entire ordered equilibrium hierarchy required in the interaction
expansion is fixed by the switched pulse derivatives in the pinned state. -/
theorem Connected.population_words (h : Connected H K) (t : Triple C)
    {r : ℂ} (hr : r ≠ 0) {σ : A →ₗ[ℂ] ℂ} {τ : B →ₗ[ℂ] ℂ}
    (he : Readings H K r (pin i σ) (pin i τ)) (hij : i ≠ j) (l : List (C × ℕ)) :
    σ (gap (Control.bath H i) l) = τ (gap (Control.bath K i) l) :=
  (h.words t (h.bath t i) l).read h hr he hij

theorem Connected.diagonal_words (h : Connected H K) (t : Triple C)
    {r : ℂ} (hr : r ≠ 0) {σ : A →ₗ[ℂ] ℂ} {τ : B →ₗ[ℂ] ℂ}
    (he : Readings H K r (pin i σ) (pin i τ)) (hij : i ≠ j) (l : List C) :
    σ (gap (fun s => H s s - H i i) l) = τ (gap (fun s => K s s - K i i) l) :=
  (h.words t (fun s => h.difference s i) l).read h hr he hij

omit [Algebra ℂ A] in
theorem jordan (ha : Commute a a') (hij : i ≠ j) :
    comm (single i i a - single j j a) (single i j a') =
      single i j (a * a') + single i j (a * a') := by
  simp only [comm, sub_mul, mul_sub, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij.symm, ha.eq, sub_zero, zero_sub, sub_neg_eq_add]

theorem Access.pow (h : Access H K a b) (hc : Connected H K) (hij : i ≠ j) (n : ℕ) :
    Access H K (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using hc.units
  | succ n ih =>
    have hb := (h _ _ hij).balance (hc.units _ _ hij.symm)
    have hv := hb.bracket (ih _ _ hij)
    rw [jordan ((Commute.refl a).pow_right n) hij,
        jordan ((Commute.refl b).pow_right n) hij, ← two_smul ℂ, ← two_smul ℂ] at hv
    rw [pow_succ', pow_succ']
    exact (Visible.scale_back (z := 2) (by norm_num) hv).spread hc.units

theorem Connected.population_powers (h : Connected H K)
    {r : ℂ} (hr : r ≠ 0) {σ : A →ₗ[ℂ] ℂ} {τ : B →ₗ[ℂ] ℂ}
    (he : Readings H K r (pin i σ) (pin i τ)) (hij : i ≠ j) (n : ℕ) :
    σ ((H j j - H i i) ^ n) = τ ((K j j - K i i) ^ n) :=
  ((h.difference j i).pow h hij n).read h hr he hij

end Control

end Quench.LocalQuench
end
