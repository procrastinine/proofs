import Kpz.YangianCorrected.CentredSlots

/-!
# Formal unitarity on the symmetric subspace

Taking adjoints reflects the shifts. The adjoint of the increasing
product cancels the increasing product with reflected shifts. The
two unreflected and reflected products agree after compression by
the shift permutation theorem.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric

open PowerSeries Fundamental Kpz.Lax

variable {s : ℕ} {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
variable {q j : Triple A} {M : ℕ → Block A}


namespace Slots

variable {R : Slots A B s} {E : B}

structure Projects (R : Slots A B s) (E : B) : Prop where
  ends : R.SymmetricEnds E
  onto : ∀ x, (∀ i j : Fin s, i.val+1 = j.val → R.swap i j * x = x) → E * x = x

lemma Projects.idempotent (h : R.Projects E) : E*E = E :=
  h.onto _ fun i j hij => (h.ends i j (by omega)).2

theorem Projects.fixes (h : R.Projects E) (hm : Solution q j M) (hs : 0 < s) :
    C E * (R.whole M * C E) = R.whole M * C E := by
  ext n
  rw [coeff_C_mul]
  apply h.onto
  intro i j hij
  rw [← coeff_C_mul]
  exact congrArg (coeff n) ((R.exchange hm hs h.ends).fixed label i j hij (label_succ hij))

variable [StarRing A] [StarModule ℂ A] [StarRing B]

structure Compatible (R : Slots A B s) : Prop where
  physical : ∀ x, R.physical (star x) = star (R.physical x)
  auxiliary : ∀ i a b, star ((R.U i).E a b) = (R.U i).E b a

lemma Compatible.cancel_list (h : R.Compatible) (hm : Solution q j M) (hc : Compact q j)
    (hs : 0 < s) (l : List (Fin s)) :
    Jet.reflected (l.map fun i => R.factor M i (label i)).prod *
      (l.map fun i => R.factor M i (label (Fin.revPerm i))).prod = 1 := by
  induction l with
  | nil => rw [List.map_nil,List.map_nil,List.prod_nil,Jet.reflected_one,one_mul]
  | cons i l ih =>
    have he : Jet.reflected (R.factor M i (label i)) *
        R.factor M i (label (Fin.revPerm i)) = 1 := by
      rw [label_rev]
      exact hm.unitary_slot hc h.physical (h.auxiliary i) hs _
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,Jet.reflected_mul,
      mul_assoc,← mul_assoc (Jet.reflected (R.factor M i (label i))),he,one_mul,ih]

theorem Compatible.cancel (h : R.Compatible) (hm : Solution q j M) (hc : Compact q j)
    (hs : 0 < s) :
    Jet.reflected (R.whole M) * product (R.factor M) (label ∘ Fin.revPerm) = 1 := by
  simpa only [whole,product,List.ofFn_eq_map,Function.comp_apply] using
    h.cancel_list hm hc hs (List.finRange s)

theorem Projects.unitary (h : R.Projects E) (he : star E = E) (hr : R.Compatible)
    (hm : Solution q j M) (hc : Compact q j) (hs : 0 < s) :
    C E * Jet.reflected (R.whole M) * R.whole M * C E = C E := by
  have ha := congrArg Jet.reflected (h.fixes hm hs)
  rw [Jet.reflected_mul,Jet.reflected_mul,Jet.reflected_C,he] at ha
  have hb := (R.exchange hm hs h.ends).reorder label Fin.revPerm
  rw [← ha,mul_assoc,mul_assoc,← mul_assoc (C E)]
  change C E * Jet.reflected (R.whole M) * (C E * product (R.factor M) label * C E) = _
  rw [← hb,← mul_assoc,← mul_assoc,ha,mul_assoc (C E),hr.cancel hm hc hs,mul_one,
    ← map_mul,h.idempotent]

end Slots
end Kpz.Yangian.Corrected.Symmetric
