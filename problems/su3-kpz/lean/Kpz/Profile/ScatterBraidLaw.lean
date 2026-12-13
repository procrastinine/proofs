import Kpz.Profile.ScatterBraidTriple

/-!
# The braid relation inside the strip

For three distinct shifts the quotient of the two exchanges commutes
with the three generators separately. A common cyclic vector fixes
its scalar. When two shifts agree, the relation follows from the
normalization and the inverse rule.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {X Y Z T : Action ι d} {ξ : ι → ℂ} {P Q : ℂ → Matrix ι ι ℂ}
  {a b c : ℂ}

structure Adjacent (X Y Z T : Action ι d) (ξ : ι → ℂ) (P : ℂ → Matrix ι ι ℂ) : Prop where
  shift : ∀ {t : ℂ}, |t.re| < 1 → ShiftExchange X Y ξ t (P t)
  next : ∀ t, Intertwines (P t) Z Z
  far : ∀ t, Intertwines (P t) T T
  zero : P 0 = 1
  inverse : ∀ {t : ℂ}, |t.re| < 1 → P (-t) * P t = 1

def Scalar (X Y Z T : Action ι d) (ξ : ι → ℂ) : Prop :=
  ∀ J : Matrix ι ι ℂ, J *ᵥ ξ = ξ → Intertwines J X X → Intertwines J Y Y →
    Intertwines J Z Z → Intertwines J T T → J = 1

lemma Adjacent.inverse_sub (h : Adjacent X Y Z T ξ P) (ha : |(a-b).re| < 1) :
    P (b-a) * P (a-b) = 1 := by
  rw [← neg_sub a b, h.inverse ha]

lemma shifted_product (X Y : Action ι d) (a b z : ℂ) :
    (X + (z+a) • 1) * (Y + (z+b) • 1) =
      (X + (a-b) • 1) * Y + (z+b) • (X+Y) + ((z+a)*(z+b)) • 1 := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  module

lemma shifted_product' (X Y : Action ι d) (a b z : ℂ) :
    (X + (z+b) • 1) * (Y + (z+a) • 1) =
      X * (Y + (a-b) • 1) + (z+b) • (X+Y) + ((z+a)*(z+b)) • 1 := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  module

lemma Adjacent.exchange (h : Adjacent X Y Z T ξ P) (ha : |(a-b).re| < 1) (z : ℂ) :
    Intertwines (P (a-b)) ((X + (z+a) • 1) * (Y + (z+b) • 1))
      ((X + (z+b) • 1) * (Y + (z+a) • 1)) := by
  rw [shifted_product, shifted_product' X Y a b]
  exact ((h.shift ha).constant.add ((h.shift ha).total.smul _)).add
    ((Intertwines.one _).smul _)

lemma Adjacent.first (h : Adjacent X Y Z T ξ P) (ha : |(a-b).re| < 1) (c z : ℂ) :
    Intertwines (P (a-b)) (triple X Y Z a b c z) (triple X Y Z b a c z) :=
  (h.exchange ha z).product ((h.next _).add ((Intertwines.one _).smul _))

lemma Adjacent.second (h : Adjacent Y Z X T ξ Q) (hb : |(b-c).re| < 1) (a z : ℂ) :
    Intertwines (Q (b-c)) (triple X Y Z a b c z) (triple X Y Z a c b z) := by
  rw [triple, triple, Matrix.mul_assoc, Matrix.mul_assoc]
  exact ((h.next _).add ((Intertwines.one _).smul _)).product (h.exchange hb z)

lemma braid_generic {r : ℝ} (hr : 1 ≤ r) (hX : TwoPoint X r)
    (hY : TwoPoint Y r) (hZ : TwoPoint Z r) (hs : Scalar X Y Z T ξ)
    (hp : Adjacent X Y Z T ξ P) (hq : Adjacent Y Z X T ξ Q)
    (ha : Apart a b) (hb : Apart b c) (hc : Apart a c) :
    P (b-c) * Q (a-c) * P (a-b) = Q (a-b) * P (a-c) * Q (b-c) := by
  let F := P (b-c) * Q (a-c) * P (a-b)
  let G := Q (a-b) * P (a-c) * Q (b-c)
  let H := Q (c-b) * P (c-a) * Q (b-a)
  have ih : G * H = 1 := by
    dsimp only [G,H]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q (b-c)), hq.inverse_sub hb.symm.2, Matrix.one_mul,
      ← Matrix.mul_assoc (P (a-c)), hp.inverse_sub hc.symm.2, Matrix.one_mul,
      hq.inverse_sub ha.symm.2]
  have he (z : ℂ) : Intertwines (H * F) (triple X Y Z a b c z) (triple X Y Z a b c z) := by
    have hf : Intertwines F (triple X Y Z a b c z) (triple X Y Z c b a z) :=
      ((hp.first hb.2 a z).trans (hq.second hc.2 b z)).trans (hp.first ha.2 c z)
    have hg : Intertwines H (triple X Y Z c b a z) (triple X Y Z a b c z) :=
      ((hq.second hb.symm.2 a z).trans (hp.first hc.symm.2 b z)).trans (hq.second ha.symm.2 c z)
    exact hg.trans hf
  have h := separate_triple hr ha hb hc hX hY hZ he
  have hi : H * F = 1 := by
    apply hs _ _ h.1 h.2.1 h.2.2
    · exact (((hq.far _).trans (hp.far _)).trans (hq.far _)).trans
        (((hp.far _).trans (hq.far _)).trans (hp.far _))
    dsimp only [H,F]
    simp only [← mulVec_mulVec, (hp.shift ha.2).highest, (hq.shift hc.2).highest,
      (hp.shift hb.2).highest, (hq.shift ha.symm.2).highest, (hp.shift hc.symm.2).highest,
      (hq.shift hb.symm.2).highest]
  change F = G
  rw [← Matrix.one_mul F, ← ih, Matrix.mul_assoc, hi, Matrix.mul_one]

theorem braid {r : ℝ} (hr : 1 ≤ r) (hX : TwoPoint X r)
    (hY : TwoPoint Y r) (hZ : TwoPoint Z r) (hs : Scalar X Y Z T ξ)
    (hp : Adjacent X Y Z T ξ P) (hq : Adjacent Y Z X T ξ Q)
    (ha : |(a-b).re| < 1) (hb : |(b-c).re| < 1) (hc : |(a-c).re| < 1) :
    P (b-c) * Q (a-c) * P (a-b) = Q (a-b) * P (a-c) * Q (b-c) := by
  by_cases h : a = b
  · subst b
    rw [sub_self, hp.zero, hq.zero, Matrix.mul_one, Matrix.one_mul]
  by_cases h' : b = c
  · subst c
    rw [sub_self, hp.zero, hq.zero, Matrix.mul_one, Matrix.one_mul]
  by_cases h'' : a = c
  · subst c
    rw [sub_self, hp.zero, hq.zero, Matrix.mul_one, Matrix.mul_one,
      hp.inverse_sub ha, hq.inverse_sub hb]
  exact braid_generic hr hX hY hZ hs hp hq ⟨h,ha⟩ ⟨h',hb⟩ ⟨h'',hc⟩

end Kpz.Profile.Scatter.Braid
