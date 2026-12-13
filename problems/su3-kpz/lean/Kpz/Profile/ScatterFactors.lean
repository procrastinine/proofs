import Kpz.Profile.ScatterInvariant

/-!
# Products and uniqueness from the lower roots

For a prescribed order it suffices to know the product at one point
per label. At the lower root of the last label every earlier factor
is invertible. The kernel therefore gives the last plane. At each
remaining root the common last factor can be cancelled on the right.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype d] [DecidableEq d] (s : α → RowLabel)

/-- Distinct rapidities along an ordered list. -/
def Separated (L : List α) : Prop := L.Pairwise fun i j => (s i).v ≠ (s j).v

lemma Separated.perm {s : α → RowLabel} {L R : List α} (h : Separated s L) (hp : L.Perm R) :
    Separated s R := hp.pairwise h (fun hne => Ne.symm hne)

lemma Separated.cons {s : α → RowLabel} {i : α} {L : List α} (h : Separated s (i :: L)) :
    (∀ j ∈ L, (s i).v ≠ (s j).v) ∧ Separated s L :=
  List.pairwise_cons.mp h

/-- Ordered product of the classical Lax factors. Coordinates are always
indexed by their labels, including after an interchange. -/
def product (L : List α) (P : α → Plane d) (z : ℂ) : Matrix d d ℂ :=
  (L.map fun i => (s i).factor (P i).val z).prod

@[simp] lemma product_nil (P : α → Plane d) (z : ℂ) : product s [] P z = 1 := rfl

lemma product_cons (i : α) (L : List α) (P : α → Plane d) (z : ℂ) :
    product s (i :: L) P z = (s i).factor (P i).val z * product s L P z := rfl

lemma product_append (L R : List α) (P : α → Plane d) (z : ℂ) :
    product s (L ++ R) P z = product s L P z * product s R P z := by
  rw [product, List.map_append, List.prod_append]
  rfl

lemma product_snoc (L : List α) (i : α) (P : α → Plane d) (z : ℂ) :
    product s (L ++ [i]) P z = product s L P z * (s i).factor (P i).val z := by
  rw [product_append, product_cons, product_nil, Matrix.mul_one]

lemma product_congr {P Q : α → Plane d} {L : List α} (he : ∀ i ∈ L, P i = Q i) (z : ℂ) :
    product s L P z = product s L Q z := by
  unfold product
  congr 1
  exact List.map_congr_left fun i hi => by rw [he i hi]

lemma product_isUnit {L : List α} (P : α → Plane d) {z : ℂ}
    (hz : ∀ i ∈ L, z.re ≠ -(s i).v) : IsUnit (product s L P z) := by
  apply List.prod_isUnit
  intro A hA
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
  exact (s i).isUnit_factor (P i).property (hz i hi)

/-- If the products agree at the lower root, the rightmost plane of the
second product lies in the rightmost plane of the first product. -/
private lemma kernel_inclusion {a : RowLabel} {P Q : Plane d} {R S : Matrix d d ℂ}
    (hR : IsUnit R) (he : R * a.factor P.val a.lower = S * a.factor Q.val a.lower) :
    P.val * Q.val = Q.val := by
  have hz : a.factor P.val a.lower * Q.val = 0 := by
    apply hR.mul_left_cancel
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, a.kill_plane Q.property, Matrix.mul_zero,
      Matrix.mul_zero]
  rw [a.factor_lower, Matrix.smul_mul] at hz
  have h₀ : (1 - P.val) * Q.val = 0 :=
    (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr a.root_ne.symm)
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h₀
  exact h₀.symm

lemma last_unique {a : RowLabel} {P Q : Plane d} {R S : Matrix d d ℂ}
    (hR : IsUnit R) (hS : IsUnit S)
    (he : R * a.factor P.val a.lower = S * a.factor Q.val a.lower) : P = Q := by
  have hp : P.valᴴ = P.val := P.property.isSelfAdjoint
  have hq : Q.valᴴ = Q.val := Q.property.isSelfAdjoint
  have h := congrArg Matrix.conjTranspose (kernel_inclusion (P := Q) (Q := P) hS he.symm)
  rw [conjTranspose_mul, hp, hq] at h
  exact Subtype.ext (h.symm.trans (kernel_inclusion (P := P) (Q := Q) hR he))

/-- The values at the lower roots already determine the whole ordered
factorization. Neither fixed ranks nor a continuity hypothesis are needed. -/
theorem product_unique {L : List α} (hs : Separated s L) {P Q : α → Plane d}
    (he : ∀ i ∈ L, product s L P (s i).lower = product s L Q (s i).lower) :
    ∀ i ∈ L, P i = Q i := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L i ih =>
    obtain ⟨ht, _, hi⟩ := List.pairwise_append.mp hs
    have hsep (j : α) (hj : j ∈ L) : (s j).v ≠ (s i).v := hi j hj i (by simp)
    have hz (j : α) (hj : j ∈ L) : (s i).lower.re ≠ -(s j).v := by
      rw [RowLabel.lower_re]
      exact fun h => (hsep j hj).symm (neg_injective h)
    have hlast : P i = Q i := by
      have e := he i (by simp)
      rw [product_snoc, product_snoc] at e
      exact last_unique (P := P i) (Q := Q i) (product_isUnit s P hz) (product_isUnit s Q hz) e
    have hprev : ∀ j ∈ L, P j = Q j := by
      apply ih ht
      intro j hj
      have e := he j (List.mem_append.mpr (Or.inl hj))
      rw [product_snoc, product_snoc, hlast] at e
      have hunit := (s i).isUnit_factor (Q i).property
        (z := (s j).lower) (by rw [RowLabel.lower_re]; exact fun h => hsep j hj (neg_injective h))
      exact hunit.mul_right_cancel e
    intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact hprev j hj
    · rwa [List.mem_singleton.mp hj]

end Kpz.Profile.Scatter
