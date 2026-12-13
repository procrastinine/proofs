module

public import Kpz.Profile.WaveSquareCompleteTable

/-!
# Concatenating factorizations along either coordinate

On the first axis the product is P₀X. On the other axis its order
is reversed. The common edge cancels from the two factorization
identities, giving the identity for the larger rectangle.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

variable {n : ℕ}

def productEdge : Edge n × Edge n → Edge n :=
  bundle (fun p z => value p.1 z * value p.2 z)
    ((value_continuous.comp (continuous_fst.fst.prodMk continuous_snd)).matrix_mul
      (value_continuous.comp (continuous_fst.snd.prodMk continuous_snd)))

lemma productEdge_continuous : Continuous (productEdge (n:=n)) := continuous_bundle _ _

lemma productEdge_value (p : Edge n × Edge n) (z : ℂ) :
    value (productEdge p) z = value p.1 z * value p.2 z := rfl

def appendEdge (e : Bool) (X Y : Edge n) :=
  if e then productEdge (Y,X) else productEdge (X,Y)

lemma appendEdge_continuous (e : Bool) :
    Continuous (fun p : Edge n × Edge n => appendEdge e p.1 p.2) := by
  cases e
  · exact productEdge_continuous
  exact productEdge_continuous.comp continuous_swap

def concatenate (e : Bool) (A B : Table n) : Table n := fun i =>
  if i.1 = e then appendEdge e (edge i.1 i.2.1 A) (edge i.1 i.2.1 B) i.2.2
  else if i.2.1 then A i else B i

lemma concatenate_continuous (e : Bool) :
    Continuous (fun p : Table n × Table n => concatenate e p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases he : i.1 = e
  · simp only [concatenate,he,ite_true]
    exact (continuous_apply i.2.2).comp ((appendEdge_continuous e).comp
      (((edge_continuous e i.2.1).comp continuous_fst).prodMk
        ((edge_continuous e i.2.1).comp continuous_snd)))
  by_cases ho : i.2.1 = true
  · simp only [concatenate,he,ho,ite_false,ite_true]
    exact (continuous_apply i).comp continuous_fst
  simp [concatenate,he,ho]
  exact (continuous_apply i).comp continuous_snd

lemma concat_along (e o : Bool) (A B : Table n) :
    edge e o (concatenate e A B) = appendEdge e (edge e o A) (edge e o B) := by
  funext i
  simp only [edge,concatenate,ite_true]

lemma concat_in (e : Bool) (A B : Table n) :
    edge (!e) false (concatenate e A B) = edge (!e) false B := by
  cases e <;> rfl

lemma concat_out (e : Bool) (A B : Table n) :
    edge (!e) true (concatenate e A B) = edge (!e) true A := by
  cases e <;> rfl

theorem concat_factor {A B : Table n} {e : Bool} (h : A.Factorization)
    (k : B.Factorization) (he : edge (!e) false A = edge (!e) true B) :
    (concatenate e A B).Factorization := by
  refine assemble ?_ ?_ ?_
  · intro a o
    cases e <;> cases a <;> cases o
    · exact (h.special false false).mul (k.special false false)
    · exact (h.special false true).mul (k.special false true)
    · exact k.special true false
    · exact h.special true true
    · exact k.special false false
    · exact h.special false true
    · exact (k.special true false).mul (h.special true false)
    · exact (k.special true true).mul (h.special true true)
  · intro a o
    by_cases ha : a = e
    · subst a
      rw [← edge_value,concat_along,appendEdge]
      split <;> simp only [productEdge_value,edge_value,h.origin,k.origin,Matrix.mul_one]
    have he' : a = !e := by cases a <;> cases e <;> first | rfl | contradiction
    subst a
    cases o
    · rw [← edge_value,concat_in,edge_value,k.origin]
    rw [← edge_value,concat_out,edge_value,h.origin]
  intro w hw
  let z := localize 1 w
  have ha := h.balance w hw
  have hb := k.balance w hw
  change A.P w * A.Q z = A.R z * A.S w at ha
  change B.P w * B.Q z = B.R z * B.S w at hb
  cases e
  · have he' : A.Q z = B.R z := congrArg (fun D => value D z) he
    change A.P w * B.P w * B.Q z = A.R z * (A.S w * B.S w)
    rw [Matrix.mul_assoc,hb,← Matrix.mul_assoc,← he',ha,Matrix.mul_assoc]
  have he' : A.P w = B.S w := congrArg (fun D => value D w) he
  change B.P w * (B.Q z * A.Q z) = B.R z * A.R z * A.S w
  rw [← Matrix.mul_assoc,hb,Matrix.mul_assoc,← he',ha,Matrix.mul_assoc]

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table
