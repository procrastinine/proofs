import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Unitary rows of overlapping local operators

The last step of the product on a half-open interval may depend on
several preceding sites. Once the beginning of that interval lies
outside the window of the step, its precise position has no effect.
Consequently the join of two rows is exactly a quotient on a fixed
window about the cut.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Window

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]


def product (V : ℕ → unitary A) (l : ℕ) : ℕ → unitary A
  | 0 => 1
  | n+1 => if l ≤ n then V n * product V l n else 1

abbrev Steps (A : Type*) [NormedRing A] [StarRing A] := ℕ → ℕ → unitary A

def row (W : Steps A) (l n : ℕ) := product (W l) l n

/-- Steps remember at most `d` earlier sites. -/
def Local (W : Steps A) (d : ℕ) : Prop :=
  ∀ ⦃l m j : ℕ⦄, l ≤ m → m + d ≤ j → W l j = W m j

variable {V U : ℕ → unitary A} {W : Steps A} {l m n k d : ℕ}

omit [CStarRing A] in
theorem product_empty (V : ℕ → unitary A) (hn : n ≤ l) : product V l n = 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [product,show ¬ l ≤ n by omega]

omit [CStarRing A] in
theorem product_step (V : ℕ → unitary A) (hn : l ≤ n) :
    product V l (n+1) = V n * product V l n := by simp [product,hn]

omit [CStarRing A] in
theorem row_step (W : Steps A) (hn : l ≤ n) :
    row W l (n+1) = W l n * row W l n := product_step _ hn

omit [CStarRing A] in
theorem product_split (V : ℕ → unitary A) (hl : l ≤ m) (hm : m ≤ n) :
    product V l n = product V m n * product V l m := by
  induction n, hm using Nat.le_induction with
  | base => rw [product_empty V le_rfl,one_mul]
  | succ n hn ih => rw [product_step V (hl.trans hn),product_step V hn,ih,mul_assoc]

omit [CStarRing A] in
theorem product_congr (h : ∀ i, l ≤ i → i < n → V i = U i) :
    product V l n = product U l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hn : l ≤ n
    · rw [product_step V hn,product_step U hn,h _ hn (by omega),ih]
      exact fun i hi hj => h i hi (by omega)
    · rw [product_empty V (by omega),product_empty U (by omega)]

omit [CStarRing A] in
theorem product_commute {X : A} (h : ∀ i, l ≤ i → i < n → Commute (V i : A) X) :
    Commute (product V l n : A) X := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih =>
    by_cases hn : l ≤ n
    · rw [product_step V hn]
      exact (h _ hn (by omega)).mul_left (ih (fun i hi hj => h i hi (by omega)))
    · rw [product_empty V (by omega)]
      exact Commute.one_left _

omit [CStarRing A] in
theorem Local.split (h : Local W d) (hl : l ≤ m) (hm : m+d ≤ k) (hk : k ≤ n) :
    row W l n = product (W m) k n * row W l k := by
  rw [row,product_split _ (by omega : l ≤ k) hk]
  congr 1
  exact product_congr fun _ hi _ => h hl (hm.trans hi)

omit [CStarRing A] in
def join (W : Steps A) (l k n : ℕ) := (row W k n)⁻¹ * row W l n * (row W l k)⁻¹

omit [CStarRing A] in
theorem Local.join_exact (h : Local W d) (hl : l ≤ m) (hm : m+d ≤ k)
    (hk : k+d ≤ n) :
    join W l k n = join W m k (k+d) := by
  rw [join,join,h.split (le_refl k) le_rfl hk,h.split (by omega : l ≤ k) le_rfl hk,
    h.split hl hm (by omega : k ≤ k+d),
    h.split le_rfl hm (by omega : k ≤ k+d)]
  group

def conjugate (Y : unitary A) (X : A) := (Y:A) * X * (Y⁻¹ : unitary A)

omit [CStarRing A] in
theorem conjugate_comp (Y Z : unitary A) (X : A) :
    conjugate (Y * Z) X = conjugate Y (conjugate Z X) := by
  simp [conjugate,mul_assoc]

omit [CStarRing A] in
theorem conjugate_fixed {Y : unitary A} {X : A} (h : Commute (Y:A) X) :
    conjugate Y X = X := by
  rw [conjugate,h.eq,mul_assoc]
  change X * ((Y * Y⁻¹ : unitary A) : A) = X
  rw [mul_inv_cancel]
  exact mul_one _

omit [CStarRing A] in
theorem Local.conjugate_end (h : Local W d) {X : A} (hl : l ≤ m) (hm : m+2*d ≤ n)
    (he : ∀ b j, b ≤ j → j+d < n → Commute (W b j : A) X) :
    conjugate (row W l n) X = conjugate (row W m n) X := by
  have hf (b : ℕ) : conjugate (row W b (m+d)) X = X :=
    conjugate_fixed (product_commute (V:=W b) fun j hj hk => he b j hj (by omega))
  rw [h.split hl le_rfl (by omega : m+d ≤ n),h.split (le_refl m) le_rfl (by omega : m+d ≤ n),
    conjugate_comp,conjugate_comp,hf,hf]

theorem norm_conjugate (Y : unitary A) (X : A) : ‖conjugate Y X‖ = ‖X‖ := by
  rw [conjugate,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem split_norm (W : Steps A) (l k n : ℕ) (J : unitary A) :
    ‖(row W l n : A) - (row W k n : A) * J * row W l k‖ =
      ‖(join W l k n : A) - J‖ := by
  rw [← CStarRing.norm_coe_unitary_mul (row W k n) ((join W l k n : A) - J),
    ← CStarRing.norm_mul_coe_unitary ((row W k n : A) * ((join W l k n : A) - J)) (row W l k),mul_sub,sub_mul]
  have he : row W k n * join W l k n * row W l k = row W l n := by unfold join; group
  rw [← he]
  rfl

end Window
end Kpz.Yangian.Corrected
