import Kpz.Yangian.PieriCount
import Kpz.Yangian.SectorMultiplicity
import Kpz.Yangian.ClassicalSelection

/-!
# The upper bound for symplectic fundamental squares

The single-site inputs are the restriction of the full exterior
algebra by the exterior Pieri rule and the primitive kernel in
degree r. Subtracting degree r−2 shows that the Levi restriction
of the primitive space is multiplicity free. The Levi bound then
leaves only two-column weights in the required range for the
tensor square.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.Columns

variable {N d n r a b c : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J L : Type*} [Fintype J] [Fintype L] {δ : ℝ}
    {S : TensorSquare V J} {R : RootBasis V (Fin n) L}

def fundamental (n : ℕ) (δ : ℝ) (r : ℕ) : Fin n → ℝ :=
  fun t => δ * box r t

/-- The first r entries consist of a ones, zeros, b minus ones.
The remaining entries start with c ones and end with zeros. -/
def leviWeight (n : ℕ) (δ : ℝ) (r a b c : ℕ) : Fin n → ℝ :=
  fun t => δ * ((box a t : ℝ) + box (r-b) t + box (r+c) t - 2 * box r t)

lemma dominant (hd : 0 < δ) (hab : a+b ≤ r) (hc : r+c ≤ n)
    {w : Fin n → ℝ} (hw : Antitone w)
    (he : w - fundamental n δ r = leviWeight n δ r a b c) : b = 0 ∨ c = 0 := by
  by_contra! hn
  let i : Fin n := ⟨r-1,by omega⟩
  let j : Fin n := ⟨r,by omega⟩
  have hh := hw (show i ≤ j by simp [i,j])
  have hi := congrFun he i
  have hj := congrFun he j
  simp only [Pi.sub_apply,fundamental,leviWeight,i,j,box,
    ite_eq_right (show ¬r-1<a by omega), ite_eq_right (show ¬r-1<r-b by omega),
    ite_eq_left (show r-1<r+c by omega), ite_eq_left (show r-1<r by omega),
    ite_eq_right (show ¬r<a by omega), ite_eq_right (show ¬r<r-b by omega),
    ite_eq_left (show r<r+c by omega), ite_eq_right (lt_irrefl r),
    Nat.cast_one, Nat.cast_zero] at hi hj
  unfold i j at hh
  linarith

lemma shape {l : ℕ} (hab : a+b ≤ r) (hc : r+c ≤ n) (hbc : b = 0 ∨ c = 0)
    (hl : l ≤ n-r-c) (hr : r = a+b+c+2*l) {w : Fin n → ℝ}
    (he : w - fundamental n δ r = leviWeight n δ r a b c) :
    ∃ u v, v ≤ u ∧ u ≤ r ∧ r+v ≤ n ∧ w = weight n δ u v := by
  refine ⟨a+l+c,l+c,by omega,by omega,by omega,?_⟩
  rw [sub_eq_iff_eq_add.mp he]
  ext t
  rw [Pi.add_apply,leviWeight,fundamental,weight,row,show a+l+c-(l+c)=a by omega,
    show a+l+c+(l+c)=r-b+c by omega, Nat.cast_add]
  rcases hbc with rfl | rfl
  · rw [Nat.sub_zero]
    ring
  rw [Nat.add_zero,Nat.add_zero]
  ring

/-- The ordinary exterior decomposition on a single site.
Multiplicity k η refers to the full exterior power of degree k.
The contraction equation subtracts the image in degree r−2. -/
structure PieriData (R : RootBasis V (Fin n) L) (δ : ℝ) (r : ℕ) where
  mult : ℕ → (Fin n → ℝ) → ℕ
  support : ∀ η, mult r η ≠ 0 → ∃ a b c, a+b ≤ r ∧ r+c ≤ n ∧
    η = leviWeight n δ r a b c
  exterior : ∀ a b c, a+b ≤ r → r+c ≤ n → ∀ k,
    mult k (leviWeight n δ r a b c) = pieri n r a b c k
  contraction : ∀ η,
    Module.finrank ℂ (R.leviHighest R.H R.E (fundamental n δ r) η) +
      (if r < 2 then 0 else mult (r-2) η) = mult r η

namespace PieriData

variable (P : PieriData R δ r)
include P

theorem primitive {η : Fin n → ℝ}
    (h : 0 < Module.finrank ℂ (R.leviHighest R.H R.E (fundamental n δ r) η)) :
    Module.finrank ℂ (R.leviHighest R.H R.E (fundamental n δ r) η) = 1 ∧
      ∃ a b c l, a+b ≤ r ∧ r+c ≤ n ∧ l ≤ n-r-c ∧ r = a+b+c+2*l ∧
        η = leviWeight n δ r a b c := by
  have he := P.contraction η
  obtain ⟨a,b,c,hab,hc,rfl⟩ := P.support η (by omega)
  rw [P.exterior a b c hab hc, P.exterior a b c hab hc] at he
  rcases primitive_count n r a b c _ he with hz | ⟨h₁,l,hl,hr⟩
  · omega
  exact ⟨h₁,a,b,c,l,hab,hc,hl,hr,rfl⟩

variable {x : Matrix (Fin d) Unit ℂ} {wt : J → Fin n → ℝ}
  (hV : V.cT ≠ 0) (hx : R.HighestColumn (fundamental n δ r) x)
  (D : S.pair.HighestSectors R R.H R.E wt)
include hV hx D

theorem multiplicity (j : J) :
    Nat.card {k // wt k = wt j} = 1 ∧
      ∃ a b c l, a+b ≤ r ∧ r+c ≤ n ∧ l ≤ n-r-c ∧ r = a+b+c+2*l ∧
        wt j - fundamental n δ r = leviWeight n δ r a b c := by
  classical
  have hh := D.levi_count hV hx (wt j)
  have hp : 0 < Nat.card {k // wt k = wt j} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨j,rfl⟩⟩, inferInstance⟩
  obtain ⟨h₁,he⟩ := P.primitive (hp.trans_le hh)
  exact ⟨by omega,he⟩

theorem distinct : Function.Injective wt := by
  classical
  intro j k he
  have hh := (P.multiplicity hV hx D k).1
  rw [Nat.card_eq_fintype_card] at hh
  have hs : Subsingleton {i // wt i = wt k} := Fintype.card_le_one_iff_subsingleton.mp hh.le
  exact congrArg Subtype.val (hs.elim (⟨j,he⟩ : {i // wt i = wt k}) ⟨k,rfl⟩)

theorem columns (hd : 0 < δ) (j : J) (hw : Antitone (wt j)) :
    ∃ u v, v ≤ u ∧ u ≤ r ∧ r+v ≤ n ∧ wt j = weight n δ u v := by
  obtain ⟨_,a,b,c,l,hab,hc,hl,hr,he⟩ := P.multiplicity hV hx D j
  exact shape hab hc (dominant hd hab hc hw he) hl hr he

end PieriData

end Kpz.Yangian.Columns
