import Kpz.YangianCorrected.CompressOrder

/-!
# Preservation of the symmetric subspace

A neighbouring pair of doublet shifts differing by one gives an
exchange matrix equal to one plus the swap. It follows that the
product preserves every neighbouring symmetry separately.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric
variable {ι B : Type*} [Ring B] [Algebra ℂ B]
variable {p : ι → ι → B} {f : ι → ℂ → B} {e : B}

namespace Exchange

theorem local_fixed (h : Exchange p f e) {i j : ι} (hi : i ≠ j)
    (c : ℂ) {R : B} (hr : p i j * R = R) :
    p i j * (f i c * f j (c+1) * R) = f i c * f j (c+1) * R := by
  have he := h.move i j hi c (c+1)
  rw [bridge,add_sub_cancel_left,one_smul] at he
  have hv : p i j * (1 + p i j) = 1 + p i j := by
    rw [mul_add,mul_one,h.involution i j hi,add_comm]
  have hs := congrArg (fun x => p i j * x) he
  rw [← mul_assoc (p i j) (1+p i j),hv,← he] at hs
  have ht := congrArg (fun x => x * R) hs
  rw [mul_assoc (p i j),mul_assoc _ (1+p i j),add_mul,hr,one_mul,mul_add,mul_add] at ht
  exact Fundamental.twice_cancel (by simpa only [two_mul] using ht)

theorem isolated {i j : ι} (h : Exchange p f e) {l r : List ι}
    (hl : (l ++ i::j::r).Nodup) (c : ι → ℂ) (hc : c j = c i + 1) :
    p i j * (((l ++ i::j::r).map fun t => f t (c t)).prod * e) =
      ((l ++ i::j::r).map fun t => f t (c t)).prod * e := by
  obtain ⟨_,ht,hd⟩ := List.nodup_append.mp hl
  obtain ⟨hi,ht⟩ := List.nodup_cons.mp ht
  obtain ⟨hj,_⟩ := List.nodup_cons.mp ht
  simp only [List.mem_cons,not_or] at hi
  have hp (u : List ι) (hi : i ∉ u) (hj : j ∉ u) :
      Commute (p i j) ((u.map fun t => f t (c t)).prod) := by
    rw [← ordered_map]
    exact h.untouched hi hj _
  have hx := hp l (fun h => hd i h i (by simp) rfl) (fun h => hd j h j (by simp) rfl)
  have hy := hp r hi.2 hj
  have he := h.local_fixed hi.1 (c i)
    (R:=(r.map fun t => f t (c t)).prod*e)
    (by rw [← mul_assoc,hy.eq,mul_assoc,h.right i j hi.1])
  simp only [List.map_append,List.map_cons,List.prod_append,List.prod_cons,hc,mul_assoc] at he ⊢
  rw [← mul_assoc,hx.eq,mul_assoc,he]

variable {s : ℕ}

theorem fixed {p : Fin s → Fin s → B} {f : Fin s → ℂ → B} (h : Exchange p f e)
    (c : Fin s → ℂ) (i j : Fin s) (hij : i.val+1 = j.val) (hc : c j = c i + 1) :
    p i j * (product f c * e) = product f c * e := by
  have hs : List.finRange s =
      (List.finRange s).take i.val ++ i::j::(List.finRange s).drop (j.val+1) := by
    have ht := List.take_append_drop i.val (List.finRange s)
    rw [List.drop_eq_getElem_cons (by simp : i.val < (List.finRange s).length),hij,
      List.drop_eq_getElem_cons (by simp : j.val < (List.finRange s).length)] at ht
    simpa using ht.symm
  rw [product,List.ofFn_eq_map,hs]
  apply h.isolated _ c hc
  rw [← hs]
  exact List.nodup_finRange _

end Exchange
end Kpz.Yangian.Corrected.Symmetric
