module

public import Kpz.Profile.WavePainleveSystem

/-!
# Evaluating polynomial expressions in a trial solution

A witness links a packed integer to the real value of a polynomial
at the local coordinate. The witnesses are closed under the operations
in the equations. Only the final small residual is unpacked.
-/

@[expose] public section

open Polynomial

namespace Kpz.Profile.Painleve

def small (k : Code) (e : ℕ) (d : ℤ) (t : ℕ) : Bool :=
  decide (((k.degree+1)*2^e*t:ℕ) ≤ d) && Code.check bits (2^e) k

noncomputable section

def Witness (s : ℝ) (k : Code) (x : ℝ) : Prop :=
  ∃ P : ℤ[X], Code.Represents bits k P ∧ aeval s P = x

namespace Witness

variable {s x y z : ℝ} {u v : Code}

lemma const (s : ℝ) (c : ℤ) : Witness s (Code.const c) (c:ℝ) := by
  exact ⟨_,Code.represents_const _ _,by simp⟩

lemma add (h : Witness s u x) (k : Witness s v y) : Witness s (u+v) (x+y) := by
  obtain ⟨_,ha,rfl⟩ := h
  obtain ⟨_,hb,rfl⟩ := k
  exact ⟨_,ha.add hb,map_add _ _ _⟩

lemma sub (h : Witness s u x) (k : Witness s v y) : Witness s (u-v) (x-y) := by
  obtain ⟨_,ha,rfl⟩ := h
  obtain ⟨_,hb,rfl⟩ := k
  exact ⟨_,ha.sub hb,map_sub _ _ _⟩

lemma mul (h : Witness s u x) (k : Witness s v y) : Witness s (u*v) (x*y) := by
  obtain ⟨_,ha,rfl⟩ := h
  obtain ⟨_,hb,rfl⟩ := k
  exact ⟨_,ha.mul hb,map_mul _ _ _⟩

lemma val (c : ℤ) (s : ℝ) (a : List ℤ) :
    Witness (localTime c s) (Code.series bits a) (value c a s * unitScale) := by
  exact ⟨_,Code.represents _ _,(div_mul_cancel₀ _ pos_unit.ne').symm⟩

lemma diff (c : ℤ) (s : ℝ) (a : List ℤ) :
    Witness (localTime c s) (Code.const 4 * Code.first bits a) (slope c a s * unitScale) := by
  refine ⟨_,(Code.represents_const _ _).mul (Code.represents_first _ _),?_⟩
  rw [slope,div_mul_cancel₀ _ pos_unit.ne',map_mul,aeval_C]
  simp

lemma accurate {d : ℤ} {e t : ℕ} (h : Witness s u x) (hs : |s| ≤ 1)
    (hu : small u e d t = true) (hd : 0 < (d:ℝ)) (ht : 0 < (t:ℝ)) (he : x = z*d) :
    |z| ≤ 1/(t:ℝ) := by
  obtain ⟨p,hp,hpx⟩ := h
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at hu
  have hh := hp.uniform hu.2 hs
  rw [hpx,he,abs_mul,abs_of_pos hd] at hh
  apply (mul_le_mul_iff_left₀ hd).mp
  apply hh.trans
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ ht]
  exact_mod_cast hu.1

end Witness

lemma mass_bound {p : List ℤ} {c : ℤ} {s : ℝ} {m : ℕ}
    (hs : |localTime c s| ≤ 1) (hp : (mass p:ℤ) ≤ m*unitScale) :
    |value c p s| ≤ (m:ℝ) := by
  rw [value,abs_div,abs_of_pos pos_unit,div_le_iff₀ pos_unit]
  apply (mass_eval _ hs).trans
  exact_mod_cast hp

end

end Kpz.Profile.Painleve
