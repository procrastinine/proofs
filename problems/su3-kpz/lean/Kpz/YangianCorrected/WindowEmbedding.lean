import Kpz.YangianCorrected.ConsistentWindows

/-!
# Common representations of local rows

A unital star homomorphism preserves the exact unitary products
and can only decrease the consistency error of a short interval.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Window
variable {A B : Type} [CStarAlgebra A] [CStarAlgebra B]


variable {U V : Steps A} {d : ℕ} {δ ε : ℝ}

def image (f : A →⋆ₐ[ℂ] B) (U : Steps A) : Steps B :=
  fun m n => Unitary.map { toFun := f, map_mul' := map_mul f, map_one' := map_one f, map_star' := map_star f } (U m n)

lemma image_apply (f : A →⋆ₐ[ℂ] B) (U : Steps A) (m n : ℕ) :
    (image f U m n : B) = f (U m n) := rfl

lemma image_quotient (f : A →⋆ₐ[ℂ] B) (U : Steps A) (m n : ℕ) :
    (quotient (image f U) m n : B) = f (quotient U m n) := by
  rw [quotient,quotient,Submonoid.coe_mul,Submonoid.coe_mul,map_mul]
  change _ * star (f (U m n)) = _ * f (star (U m n : A))
  rw [map_star]
  rfl

lemma image_whole (f : A →⋆ₐ[ℂ] B) (U : Steps A) (d m n : ℕ) :
    (row (truncate (image f U) d) m n : B) = f (row (truncate U d) m n) := by
  by_cases h : m ≤ n
  · induction n,h using Nat.le_induction with
    | base => simp [row,product_empty _ le_rfl]
    | succ n h ih =>
      rw [row_step _ h,row_step _ h,Submonoid.coe_mul,Submonoid.coe_mul,map_mul,ih,
        truncate,truncate,image_quotient]
  · simp [row,product_empty _ (le_of_not_ge h)]

lemma Consistent.enlarge (h : Consistent U d δ) (he : δ ≤ ε) : Consistent U d ε :=
  ⟨h.empty, fun l j ha hb => (h.difference l j ha hb).trans he⟩

lemma Consistent.image (h : Consistent U d δ) (f : A →⋆ₐ[ℂ] B) :
    Consistent (Window.image f U) d δ where
  empty l := Subtype.ext (by rw [image_apply,h.empty,Submonoid.coe_one,map_one];rfl)
  difference l j h₁ h₂ := by
    rw [image_quotient,image_quotient,← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le f _).trans (h.difference l j h₁ h₂)

lemma separate_of_disjoint (h : ∀ m n a b, n ≤ a → Commute (U m n : A) (V a b : A))
    (d : ℕ) : Separate (truncate U d) (truncate V d) d := by
  have k (m n a b) (he : n ≤ a) : Commute (U m n) (V a b) := Subtype.ext (h m n a b he).eq
  intro l i m j _ _ he
  let x := max l (i-d)
  let y := max m (j-d)
  have h₁ (n) (hn : n ≤ i+1) : Commute (U x n) (quotient V y j) :=
    (k x n y _ (by unfold y;omega)).mul_right (k x n y _ (by unfold y;omega)).inv_right
  have h₂ : Commute (quotient U x i) (quotient V y j) :=
    (h₁ _ le_rfl).mul_left (h₁ _ (by omega)).inv_left
  exact congrArg Subtype.val h₂.eq

variable {D : Type} [CStarAlgebra D] {Z : Steps B}

lemma paired (f : A →⋆ₐ[ℂ] D) (g : B →⋆ₐ[ℂ] D) (K : unitary D)
    (hu : Consistent U d ε) (hv : Consistent Z d ε)
    (hε : 0 ≤ ε)
    (he : ∀ m n a b, n ≤ a ∨ b ≤ m → Commute (f (U m n)) (g (Z a b)))
    (hs : ∀ m n, m ≤ n → n ≤ m+2*d+1 →
      ‖f (U m n) * g (Z m n) * K - K * (g (Z m n) * f (U m n))‖ ≤ ε)
    {l n : ℕ} (hl : l ≤ n) :
    let X := f (row (truncate U d) l n)
    let Y := g (row (truncate Z d) l n)
    ‖X * Y * K - K * (Y * X)‖ ≤ (2 * ((n-l:ℕ):ℝ) + 1) * (8*(d:ℝ)+5) * ε := by
  have hh := (hu.image f).interchange (hv.image g) hε
    (separate_of_disjoint (fun _ _ _ _ h => he _ _ _ _ (.inl h)) d)
    (separate_of_disjoint (fun _ _ _ _ h => (he _ _ _ _ (.inr h)).symm) d)
    K hs hl
  simp only [mismatch,Submonoid.coe_mul,image_whole] at hh
  exact hh

end Kpz.Yangian.Corrected.Window

