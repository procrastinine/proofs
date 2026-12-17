import Kpz.Yangian.Words
import Kpz.Yangian.Orbit

/-!
# Overlap of extremal vectors without a choice of simple roots

Suppose the Lie image is spanned by matrices preserving a row
and matrices annihilating a column. If the row and column paired
to zero, then inserting any word of spin generators between them
would still give zero. Each commutator needed to pass a generator
to the far end has one fewer factor.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Extreme

open scoped ComplexOrder


variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

variable {x : Matrix Unit (Fin d) ℂ} {y : Matrix (Fin d) Unit ℂ}

def leftLine (x : Matrix Unit (Fin d) ℂ) : Submodule ℂ (One d) where
  carrier := {A | ∃ c : ℂ, x * A = c • x}
  zero_mem' := ⟨0,by rw [Matrix.mul_zero,zero_smul]⟩
  add_mem' := by
    rintro A B ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨z+w,by rw [Matrix.mul_add,hz,hw,add_smul]⟩
  smul_mem' := by
    rintro c A ⟨z,hz⟩
    exact ⟨c*z,by rw [Matrix.mul_smul,hz,smul_smul]⟩

def annihilator (y : Matrix (Fin d) Unit ℂ) : Submodule ℂ (One d) where
  carrier := {A | A * y = 0}
  zero_mem' := Matrix.zero_mul _
  add_mem' := by
    intro A B ha hb
    change A * y = 0 at ha
    change B * y = 0 at hb
    change (A+B) * y = 0
    rw [Matrix.add_mul,ha,hb,add_zero]
  smul_mem' := by
    intro c A ha
    change A * y = 0 at ha
    change (c • A) * y = 0
    rw [Matrix.smul_mul,ha,smul_zero]

private lemma shorter (p q : List (Fin N)) {A : One d} (ha : A ∈ lieImage V)
    (h : ∀ w : List (Fin N), w.length ≤ p.length + q.length + 1 →
      x * spinWord V w * y = 0) :
    x * (spinWord V p * (A * spinWord V q)) * y = 0 := by
  obtain ⟨z,rfl⟩ := ha
  rw [V.lc_apply,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul]
  have he := h (p++b::q) (by simp only [List.length_append,List.length_cons]; omega)
  rw [spinWord_append,spinWord_cons] at he
  rw [he,smul_zero]

private lemma transfer (p q : List (Fin N)) {A : One d}
    (ha : A ∈ lieImage V) (hy : A * y = 0)
    (h : ∀ w : List (Fin N), w.length ≤ p.length + q.length →
      x * spinWord V w * y = 0) :
    x * (spinWord V p * (A * spinWord V q)) * y = 0 := by
  induction q generalizing p with
  | nil =>
    rw [spinWord_nil,mul_one,Matrix.mul_assoc,Matrix.mul_assoc,hy,Matrix.mul_zero,Matrix.mul_zero]
  | cons b q ih =>
    have he := shorter p q (lieImage_ad ha (spin_mem V b)) (x:=x) (y:=y)
      (fun w hw => h w (by simp only [List.length_cons]; omega))
    have hg := ih (p++[b]) (fun w hw => h w (by
      simp only [List.length_append,List.length_nil,List.length_cons] at hw ⊢
      omega))
    rw [spinWord_append,spinWord_single,mul_assoc (spinWord V p)] at hg
    rw [spinWord_cons,← mul_assoc A,show A * V.T b = adM A (V.T b) + V.T b * A by
      rw [ad_apply,sub_add_cancel],add_mul,mul_add,Matrix.mul_add,Matrix.add_mul,
      he,mul_assoc (V.T b),hg,zero_add]

theorem overlap (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : lieImage V ≤ leftLine x ⊔ (lieImage V ⊓ annihilator y)) : x * y ≠ 0 := by
  intro hxy
  have hz (n : ℕ) : ∀ w : List (Fin N), w.length ≤ n → x * spinWord V w * y = 0 := by
    induction n with
    | zero =>
      intro w hw
      have : w = [] := List.length_eq_zero_iff.mp (by omega)
      rw [this,spinWord_nil,Matrix.mul_one,hxy]
    | succ n ih =>
      rintro (_ | ⟨b,w⟩) hw
      · rw [spinWord_nil,Matrix.mul_one,hxy]
      have hh : w.length ≤ n := by rw [List.length_cons] at hw; omega
      obtain ⟨A,⟨z,hz⟩,B,⟨hb,hb'⟩,he⟩ := Submodule.mem_sup.mp (hs (spin_mem V b))
      have ht := transfer [] w hb hb' (x:=x) (y:=y) (fun v hv => ih v ((show v.length ≤ w.length by simpa using hv).trans hh))
      rw [spinWord_nil,one_mul] at ht
      rw [spinWord_cons,← he,add_mul,Matrix.mul_add,Matrix.add_mul,ht,add_zero,
        ← Matrix.mul_assoc x,hz,Matrix.smul_mul,Matrix.smul_mul,ih w hh,smul_zero]
  have hall (A : One d) : x * A * y = 0 := by
    have ha : A ∈ wordSpan V := by rw [wordSpan_top]; exact Submodule.mem_top
    unfold wordSpan at ha
    induction ha using Submodule.span_induction with
    | mem A ha =>
      obtain ⟨w,rfl⟩ := ha
      exact hz _ w le_rfl
    | zero => rw [Matrix.mul_zero,Matrix.zero_mul]
    | add _ _ _ _ ha hb => rw [Matrix.mul_add,Matrix.add_mul,ha,hb,add_zero]
    | smul c _ _ ha => rw [Matrix.mul_smul,Matrix.smul_mul,ha,smul_zero]
  obtain ⟨i,hi⟩ : ∃ i, x () i ≠ 0 := by
    by_contra! h
    exact hx (Matrix.ext fun _ i => h i)
  obtain ⟨j,hj⟩ : ∃ j, y j () ≠ 0 := by
    by_contra! h
    exact hy (Matrix.ext fun j _ => h j)
  have he := congrArg (fun A => A () ()) (hall (Matrix.single i j 1))
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,hi,hj] at he

end Extreme
end Kpz.ThermalCurrent
