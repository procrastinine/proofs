import Kpz.Lax.Site

/-!
# The auxiliary representation: relations of `gl(d)` on `Sym^s ℂ^d`

`GlRel A d s` is a family `g a b` (`a b : Fin d`) in a `ℂ`-algebra `A` satisfying the relations of
the generators `G_ab = a_a^† a_b` of `gl(d)` restricted to `Sym^s ℂ^d` (sec:lax):

* `[G_ab, G_ce] = δ_bc G_ae - δ_ea G_cb`;
* the rank-one relation `G_ab G_ce - G_ae G_cb = δ_bc G_ae - δ_ec G_ab`
  (`a_a^† a_b a_c^† a_e = a_a^† a_c^† a_b a_e + δ_bc a_a^† a_e`);
* `Σ_a G_aa = s`.

From these: `Σ_b G_ab G_bc = (s+d-1) G_ac` (proof of lem:onesite) and `Σ_a G_ab G_ca = (s-1) G_cb + s δ_bc`.
The concrete instance (`Kpz/Lax/Model.lean`) is `G_ab` = restriction of `Σ_i e_ab^{(i)}` to the
symmetric subspace of `(ℂ^d)^{⊗s}`.
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Matrix Finset

namespace Kpz.Lax

/-- Generators of `gl(d)` with the relations of `Sym^s ℂ^d`. -/
structure GlRel (A : Type*) [Ring A] [Algebra ℂ A] (d s : ℕ) where
  g : Fin d → Fin d → A
  comm : ∀ a b c e, g a b * g c e - g c e * g a b
      = (if b = c then g a e else 0) - (if e = a then g c b else 0)
  rank1 : ∀ a b c e, g a b * g c e - g a e * g c b
      = (if b = c then g a e else 0) - (if e = c then g a b else 0)
  tr : ∑ a, g a a = (s : ℂ) • (1 : A)

namespace GlRel

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s : ℕ} (L : GlRel A d s)

lemma comm' (a b c e : Fin d) : L.g a b * L.g c e
    = L.g c e * L.g a b + ((if b = c then L.g a e else 0) - (if e = a then L.g c b else 0)) := by
  rw [← L.comm]; abel

/-- Proof of lem:onesite: `Σ_b G_ab G_bc = (s+d-1) G_ac`. -/
lemma quad (a c : Fin d) : ∑ b, L.g a b * L.g b c = ((s : ℂ) + d - 1) • L.g a c := by
  have h : ∀ b, L.g a b * L.g b c
      = L.g a c * L.g b b + (L.g a c - if c = b then L.g a b else 0) := by
    intro b
    have := L.rank1 a b b c
    simp only [if_true] at this
    rw [← this]; abel
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, L.tr, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    mul_smul_comm, mul_one]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- `Σ_a G_ab G_ca = (s-1) G_cb + s δ_bc`. -/
lemma sum_g_g (b c : Fin d) :
    ∑ a, L.g a b * L.g c a = ((s : ℂ) - 1) • L.g c b + if b = c then (s : ℂ) • (1 : A) else 0 := by
  have h : ∀ a, L.g a b * L.g c a
      = L.g c a * L.g a b + ((if b = c then L.g a a else 0) - L.g c b) := by
    intro a
    rw [L.comm' a b c a]; simp
  simp_rw [h]
  rw [Finset.sum_add_distrib, L.quad c b, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  by_cases hbc : b = c
  · simp only [hbc, if_true]; rw [L.tr]; module
  · simp only [hbc, if_false, Finset.sum_const_zero]; module

/-- The Casimir of the conjugation action, `𝒞 M = ½ Σ_{e,f} [G_ef, [G_fe, M]]`
(sec:lax, before lem:onesite: `𝒞 = Σ_a [T^a,[T^a,·]]`, equal to this by `Σ_a t^a ⊗ t^a = ½(swap - 1/d)`). -/
def cas (M : A) : A :=
  (2 : ℂ)⁻¹ • ∑ e, ∑ f, (L.g e f * (L.g f e * M - M * L.g f e)
    - (L.g f e * M - M * L.g f e) * L.g e f)

/-- `Q(Y) = Σ_ab Y_ab G_ab` (sec:lax). -/
def Q (Y : Matrix (Fin d) (Fin d) ℂ) : A := ∑ a, ∑ b, Y a b • L.g a b

lemma g_comm_g_same (f a b : Fin d) :
    L.g f f * L.g a b - L.g a b * L.g f f
      = ((if f = a then (1 : ℂ) else 0) - (if b = f then 1 else 0)) • L.g a b := by
  rw [L.comm f f a b]
  by_cases h1 : f = a <;> by_cases h2 : b = f
  · subst h1; subst h2; simp
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

/-- `𝒞 G_ab = d G_ab - s δ_ab`. -/
lemma cas_g (a b : Fin d) :
    L.cas (L.g a b) = (d : ℂ) • L.g a b - if a = b then (s : ℂ) • (1 : A) else 0 := by
  unfold cas
  have h1 : ∀ e f, L.g f e * L.g a b - L.g a b * L.g f e
      = (if e = a then L.g f b else 0) - (if b = f then L.g a e else 0) := fun e f => L.comm f e a b
  simp_rw [h1]
  have h2 : ∀ e f, L.g e f * ((if e = a then L.g f b else 0) - (if b = f then L.g a e else 0))
      - ((if e = a then L.g f b else 0) - (if b = f then L.g a e else 0)) * L.g e f
      = (if e = a then (L.g e f * L.g f b - L.g f b * L.g e f) else 0)
        - (if b = f then (L.g e f * L.g a e - L.g a e * L.g e f) else 0) := by
    intro e f
    split_ifs <;> noncomm_ring
  simp_rw [h2]
  have h3 : ∑ e, ∑ f, ((if e = a then (L.g e f * L.g f b - L.g f b * L.g e f) else 0)
        - (if b = f then (L.g e f * L.g a e - L.g a e * L.g e f) else 0))
      = ∑ f, (L.g a f * L.g f b - L.g f b * L.g a f)
        - ∑ e, (L.g e b * L.g a e - L.g a e * L.g e b) := by
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    · simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [Finset.sum_ite_eq']; simp
    · rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _
      rw [Finset.sum_ite_eq]; simp
  rw [h3]
  have h4 : ∀ f, L.g a f * L.g f b - L.g f b * L.g a f
      = L.g a b - if b = a then L.g f f else 0 := by
    intro f; rw [L.comm a f f b]; simp
  have h5 : ∀ e, L.g e b * L.g a e - L.g a e * L.g e b
      = (if b = a then L.g e e else 0) - L.g a b := by
    intro e; rw [L.comm e b a e]; simp
  simp_rw [h4, h5]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  by_cases hab : a = b
  · subst hab; simp only [if_true]; rw [L.tr]; module
  · simp only [hab, Ne.symm hab, if_false, Finset.sum_const_zero]
    module

lemma cas_add (M N : A) : L.cas (M + N) = L.cas M + L.cas N := by
  unfold cas
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro e _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro f _
  noncomm_ring

lemma cas_smul (c : ℂ) (M : A) : L.cas (c • M) = c • L.cas M := by
  unfold cas
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro f _
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    smul_sub]

/-- The Casimir as a linear map. -/
def casL : A →ₗ[ℂ] A where
  toFun := L.cas
  map_add' := L.cas_add
  map_smul' := L.cas_smul

lemma cas_sum {ι : Type*} (t : Finset ι) (f : ι → A) :
    L.cas (∑ i ∈ t, f i) = ∑ i ∈ t, L.cas (f i) := map_sum L.casL f t

lemma cas_one : L.cas 1 = 0 := by
  unfold cas; simp

/-- `𝒞 Q(Y) = d Q(Y)` for traceless `Y` (sec:lax, before lem:onesite). -/
lemma cas_Q (Y : Matrix (Fin d) (Fin d) ℂ) (hY : trace Y = 0) : L.cas (L.Q Y) = (d : ℂ) • L.Q Y := by
  unfold Q
  rw [L.cas_sum]
  simp_rw [L.cas_sum, L.cas_smul, L.cas_g]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have : ∑ x, Y x x • (s : ℂ) • (1 : A) = 0 := by
    rw [← Finset.sum_smul]
    have : ∑ x, Y x x = 0 := hY
    rw [this, zero_smul]
  rw [this, sub_zero, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro b _
  rw [smul_comm]

end GlRel

end Kpz.Lax
