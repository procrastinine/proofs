import Kpz.ThermalCorrected.CellStrings
import Kpz.YangianCorrected.MemoryAction

/-!
# Expanding a sweep over the cells at either end

A sweep crosses an edge between cells by an open join. We write its action
as the identity plus a difference. The identity separates the two sides.
For the difference we expose one more cell of the density and repeat. The
result is a sum over strings of cells connected by differences. A second
sum contains the configurations in which the next cell does not fit.
-/

noncomputable section

open Finset

namespace Kpz.ThermalTransport.FiniteRow.Renewal

open Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    {W : Steps A} {d m : ℕ} {p : Cell m → ℝ} {D : ℕ → Cell m → A} {a b e : ℕ}

/-- The densities of successive cells beginning at a. -/
def along (D : ℕ → Cell m → A) : ℕ → List (Cell m) → A
  | _, [] => 1
  | a, x::l => D a x * along D (a+Cell.size x) l

lemma along_append (a : ℕ) (l l' : List (Cell m)) :
    along D a (l ++ l') = along D a l * along D (a+Cell.total l) l' := by
  induction l generalizing a with
  | nil => simp [along,Cell.total,duration]
  | cons x l ih =>
    rw [List.cons_append,along,along,ih,mul_assoc,Cell.total_cons,Nat.add_assoc]

/-- Differences across all edges of a string, from its beginning up to
the edge at its right end. -/
def back (W : Steps A) (d : ℕ) : ℕ → List (Cell m) → AddMonoid.End A
  | _, [] => 1
  | a, x::l => rotate A (row W a (a+Cell.size x))⁻¹ *
      (rotate A (edge W d (a+Cell.size x)) - 1) * back W d (a+Cell.size x) l

lemma back_cons (a : ℕ) (x : Cell m) (l : List (Cell m)) (Z : A) :
    back W d a (x::l) Z = rotate A (row W a (a+Cell.size x))⁻¹
      ((rotate A (edge W d (a+Cell.size x)) - 1) (back W d (a+Cell.size x) l Z)) := rfl

lemma back_concat (a : ℕ) (l : List (Cell m)) (x : Cell m) :
    back W d a (l ++ [x]) = back W d a l *
      (rotate A (row W (a+Cell.total l) (a+Cell.total l+Cell.size x))⁻¹ *
        (rotate A (edge W d (a+Cell.total l+Cell.size x)) - 1)) := by
  induction l generalizing a with
  | nil => simp [back,Cell.total,duration]
  | cons y l ih =>
    rw [List.cons_append,back,back,ih,Cell.total_cons,← Nat.add_assoc,mul_assoc,mul_assoc,
      mul_assoc]

private lemma weight_cons (x : Cell m) (l : List (Cell m)) :
    weight p (x::l) = p x * weight p l := by simp [weight]

private lemma weight_concat (l : List (Cell m)) (x : Cell m) :
    weight p (l ++ [x]) = weight p l * p x := by simp [weight]

variable (τ : A →ₗ[ℝ] ℂ)

/-- One more cell is exposed to the right of a string at a time. -/
theorem right_expansion {R B X : ℕ → A}
    (hR : ∀ a ≤ e, R a = ∑ x ∈ Cell.upTo m (e-a), p x • (D a x * R (a+Cell.size x)) + B a)
    (hX : ∀ a b, a + d ≤ b → b ≤ e →
      X a = rotate A (row W a b)⁻¹ (rotate A (edge W d b) (X b)))
    (hd : d ≤ m+1) (ha : a ≤ e) (P : A) (Λ : AddMonoid.End A) :
    τ (P * R a * Λ (rotate A (edge W d a) (X a))) =
      ∑ l ∈ Cell.strings m (e-a), weight p l •
        τ (P * along D a l * R (a+Cell.total l) *
          Λ (linked (rotate A) (cells W d a (l.map Cell.size)) (X (a+Cell.total l)))) +
      ∑ l ∈ Cell.strings m (e-a), weight p l •
        τ (P * along D a l * B (a+Cell.total l) *
          Λ (linked (rotate A) (cells W d a (l.map Cell.size))
            ((rotate A (edge W d (a+Cell.total l)) - 1) (X (a+Cell.total l))))) := by
  obtain ⟨N,hN⟩ : ∃ N, N = e-a := ⟨_,rfl⟩
  induction N using Nat.strong_induction_on generalizing a P Λ with
  | ind N ih =>
    have hs : rotate A (edge W d a) (X a) = X a + (rotate A (edge W d a) - 1) (X a) := by
      change _ = X a + (rotate A (edge W d a) (X a) - X a)
      abel
    have hx : ∀ x ∈ Cell.upTo m (e-a),
        τ (P * (D a x * R (a+Cell.size x)) * Λ ((rotate A (edge W d a) - 1) (X a))) =
        ∑ l ∈ Cell.strings m (e-a-Cell.size x), weight p l •
          τ (P * along D a (x::l) * R (a+Cell.total (x::l)) *
            Λ (linked (rotate A) (cells W d a ((x::l).map Cell.size))
              (X (a+Cell.total (x::l))))) +
        ∑ l ∈ Cell.strings m (e-a-Cell.size x), weight p l •
          τ (P * along D a (x::l) * B (a+Cell.total (x::l)) *
            Λ (linked (rotate A) (cells W d a ((x::l).map Cell.size))
              ((rotate A (edge W d (a+Cell.total (x::l))) - 1)
                (X (a+Cell.total (x::l)))))) := by
      intro x hx
      have h₁ := Cell.mem_upTo.mp hx
      have h₂ := Cell.lower x
      have hi := ih (e-(a+Cell.size x)) (by omega) (a:=a+Cell.size x) (by omega)
        (P * D a x) (Λ * ((rotate A (edge W d a) - 1) *
          rotate A (row W a (a+Cell.size x))⁻¹)) rfl
      rw [hX a (a+Cell.size x) (by omega) (by omega),← mul_assoc]
      refine hi.trans ?_
      rw [show e-a-Cell.size x = e-(a+Cell.size x) by omega]
      simp only [Cell.total_cons,along,← Nat.add_assoc,← mul_assoc]
      rfl
    rw [Cell.sum_strings,Cell.sum_strings,hs,map_add,mul_add,map_add]
    conv_lhs => rw [add_comm]
    nth_rw 1 [hR a ha]
    rw [mul_add,add_mul,map_add,Finset.mul_sum,Finset.sum_mul,map_sum]
    have ht : ∀ x ∈ Cell.upTo m (e-a),
        τ (P * (p x • (D a x * R (a+Cell.size x))) *
          Λ ((rotate A (edge W d a) - 1) (X a))) =
        ∑ l ∈ Cell.strings m (e-a-Cell.size x), weight p (x::l) •
          τ (P * along D a (x::l) * R (a+Cell.total (x::l)) *
            Λ (linked (rotate A) (cells W d a ((x::l).map Cell.size))
              (X (a+Cell.total (x::l))))) +
        ∑ l ∈ Cell.strings m (e-a-Cell.size x), weight p (x::l) •
          τ (P * along D a (x::l) * B (a+Cell.total (x::l)) *
            Λ (linked (rotate A) (cells W d a ((x::l).map Cell.size))
              ((rotate A (edge W d (a+Cell.total (x::l))) - 1)
                (X (a+Cell.total (x::l)))))) := by
      intro x hx'
      rw [mul_smul_comm,smul_mul_assoc,map_smul,hx x hx',smul_add,Finset.smul_sum,
        Finset.smul_sum]
      simp only [weight_cons,smul_smul]
    rw [sum_congr rfl ht,sum_add_distrib]
    simp only [weight,along,Cell.total,duration,List.map_nil,List.prod_nil,List.sum_nil,
      one_smul,mul_one,Nat.add_zero]
    have h₀ : ∀ Z, linked (rotate A) (cells W d a []) Z = Z := fun Z => rfl
    rw [h₀,h₀]
    abel

/-- One more cell is exposed to the left of a string at a time. -/
theorem left_expansion {E H : ℕ → A} {G : A} (hW : Local W d)
    (hE : ∀ y, e ≤ y → y ≤ b → E y = ∑ x ∈ Cell.upTo m (y-e),
      p x • (E (y-Cell.size x) * D (y-Cell.size x) x) + H y)
    (hG : ∀ y x, e ≤ y → y + Cell.size x ≤ b → Commute (D y x) G)
    (hd : d ≤ m+1) (he : d ≤ e) (ha : e ≤ a) (hb : a ≤ b) (P Z : A) (Φ : AddMonoid.End A) :
    τ (E a * G * P * Φ (rotate A (row W 0 a)⁻¹ (rotate A (edge W d a) Z))) =
      ∑ l ∈ Cell.strings m (a-e), weight p l •
        τ (E (a-Cell.total l) * G * (along D (a-Cell.total l) l * P) *
          Φ (rotate A (row W 0 (a-Cell.total l))⁻¹ (back W d (a-Cell.total l) l Z))) +
      ∑ l ∈ Cell.strings m (a-e), weight p l •
        τ (H (a-Cell.total l) * G * (along D (a-Cell.total l) l * P) *
          Φ (rotate A (row W 0 (a-Cell.total l))⁻¹
            ((rotate A (edge W d (a-Cell.total l)) - 1)
              (back W d (a-Cell.total l) l Z)))) := by
  obtain ⟨N,hN⟩ : ∃ N, N = a-e := ⟨_,rfl⟩
  induction N using Nat.strong_induction_on generalizing a P Z with
  | ind N ih =>
    have hs : rotate A (edge W d a) Z = Z + (rotate A (edge W d a) - 1) Z := by
      change _ = Z + (rotate A (edge W d a) Z - Z)
      abel
    have hx : ∀ x ∈ Cell.upTo m (a-e),
        τ (E (a-Cell.size x) * D (a-Cell.size x) x * G * P *
          Φ (rotate A (row W 0 a)⁻¹ ((rotate A (edge W d a) - 1) Z))) =
        ∑ l ∈ Cell.strings m (a-e-Cell.size x), weight p l •
          τ (E (a-Cell.total (l++[x])) * G * (along D (a-Cell.total (l++[x])) (l++[x]) * P) *
            Φ (rotate A (row W 0 (a-Cell.total (l++[x])))⁻¹
              (back W d (a-Cell.total (l++[x])) (l++[x]) Z))) +
        ∑ l ∈ Cell.strings m (a-e-Cell.size x), weight p l •
          τ (H (a-Cell.total (l++[x])) * G * (along D (a-Cell.total (l++[x])) (l++[x]) * P) *
            Φ (rotate A (row W 0 (a-Cell.total (l++[x])))⁻¹
              ((rotate A (edge W d (a-Cell.total (l++[x]))) - 1)
                (back W d (a-Cell.total (l++[x])) (l++[x]) Z)))) := by
      intro x hx
      have h₁ := Cell.mem_upTo.mp hx
      have h₂ := Cell.lower x
      have h₃ : a-Cell.size x+Cell.size x = a := by omega
      let Z' := rotate A (row W (a-Cell.size x) a)⁻¹ ((rotate A (edge W d a) - 1) Z)
      have hi := ih (a-Cell.size x-e) (by omega) (a:=a-Cell.size x) (by omega) (by omega)
        (D (a-Cell.size x) x * P) Z' rfl
      have hr : rotate A (row W 0 a)⁻¹ ((rotate A (edge W d a) - 1) Z) =
          rotate A (row W 0 (a-Cell.size x))⁻¹
            (rotate A (edge W d (a-Cell.size x)) Z') := by
        have hl := local_step hW (l:=0) (k:=a-Cell.size x) (by omega)
          (hd.trans (Cell.lower x))
        rw [h₃] at hl
        rw [hl,map_mul,map_mul]
        rfl
      rw [hr,mul_assoc (E _) (D _ x) G,(hG _ x (by omega) (by omega)).eq,
        ← mul_assoc,mul_assoc (E _ * G)]
      refine hi.trans ?_
      rw [show a-e-Cell.size x = a-Cell.size x-e by omega]
      have ht : ∀ l ∈ Cell.strings m (a-Cell.size x-e),
          a-Cell.size x-Cell.total l = a-Cell.total (l++[x]) ∧
          a-Cell.total (l++[x])+Cell.total l = a-Cell.size x := by
        intro l hl
        have := Cell.mem_strings.mp hl
        rw [Cell.total_concat]
        omega
      have hal : ∀ l ∈ Cell.strings m (a-Cell.size x-e),
          along D (a-Cell.total (l++[x])) l * (D (a-Cell.size x) x * P) =
            along D (a-Cell.total (l++[x])) (l++[x]) * P := by
        intro l hl
        rw [along_append,(ht l hl).2]
        simp [along,mul_assoc]
      have hbk : ∀ l ∈ Cell.strings m (a-Cell.size x-e),
          back W d (a-Cell.total (l++[x])) l Z' =
            back W d (a-Cell.total (l++[x])) (l++[x]) Z := by
        intro l hl
        rw [back_concat,(ht l hl).2,h₃]
        rfl
      congr 1 <;> refine sum_congr rfl fun l hl => ?_ <;>
        rw [(ht l hl).1,hal l hl,hbk l hl]
    rw [Cell.sum_strings_last,Cell.sum_strings_last,hs,map_add,map_add,mul_add,map_add]
    conv_lhs => rw [add_comm]
    nth_rw 1 [hE a ha hb]
    rw [add_mul,add_mul,add_mul,map_add,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,map_sum]
    have ht : ∀ x ∈ Cell.upTo m (a-e),
        τ (p x • (E (a-Cell.size x) * D (a-Cell.size x) x) * G * P *
          Φ (rotate A (row W 0 a)⁻¹ ((rotate A (edge W d a) - 1) Z))) =
        ∑ l ∈ Cell.strings m (a-e-Cell.size x), weight p (l++[x]) •
          τ (E (a-Cell.total (l++[x])) * G * (along D (a-Cell.total (l++[x])) (l++[x]) * P) *
            Φ (rotate A (row W 0 (a-Cell.total (l++[x])))⁻¹
              (back W d (a-Cell.total (l++[x])) (l++[x]) Z))) +
        ∑ l ∈ Cell.strings m (a-e-Cell.size x), weight p (l++[x]) •
          τ (H (a-Cell.total (l++[x])) * G * (along D (a-Cell.total (l++[x])) (l++[x]) * P) *
            Φ (rotate A (row W 0 (a-Cell.total (l++[x])))⁻¹
              ((rotate A (edge W d (a-Cell.total (l++[x]))) - 1)
                (back W d (a-Cell.total (l++[x])) (l++[x]) Z)))) := by
      intro x hx'
      rw [smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,map_smul,hx x hx',smul_add,
        Finset.smul_sum,Finset.smul_sum]
      simp only [weight_concat,smul_smul,mul_comm (p x)]
    rw [sum_congr rfl ht,sum_add_distrib]
    simp only [weight,along,back,Cell.total,duration,List.map_nil,List.prod_nil,List.sum_nil,
      one_smul,one_mul,Nat.sub_zero,AddMonoid.End.coe_one,id_eq]
    abel

end Kpz.ThermalTransport.FiniteRow.Renewal
