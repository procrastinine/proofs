module

public import Quench.Network.Loss

/-!
# Any path between opposite rows meets every intermediate row
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Slices

open scoped Classical

variable {V E : Type*} {P : Model V E} {r s : Setoid V} {T F : Finset E}
    {a : V × V} {x u v : V} {e : E} {j : ℕ}

variable {S : Slices P}

theorem crossing {ω : Finset E} (hx : S.row x < j) (hy : j ≤ S.row v)
    (h : links P.ends ω x v) :
    ∃ u, S.row u = j ∧ links P.ends ω x u := by
  by_contra! hn
  let r := links P.ends ω
  let f (a : V) := r x a ∧ S.row a < j
  have hs (a b : V) (hr : r a b) (ht : S.row b ≤ S.row a + 1) (ha : f a) : f b := by
    have hb := r.trans' ha.1 hr
    exact ⟨hb, lt_of_le_of_ne (ht.trans (Nat.succ_le_of_lt ha.2))
      (fun he => hn b he hb)⟩
  have hl : r ≤ Setoid.ker f := by
    refine links_le.mpr fun e he => ?_
    have hh := (links_le.mp (le_refl (links P.ends ω))) e he
    obtain ⟨ha,hb⟩ := S.first e
    obtain ⟨hc,hd⟩ := S.last e
    change f (P.ends e).1 = f (P.ends e).2
    exact propext ⟨hs _ _ hh (hd.trans (Nat.succ_le_succ ha)),
      hs _ _ (r.symm' hh) (hb.trans (Nat.succ_le_succ hc))⟩
  have he : f x = f v := hl h
  exact hy.not_gt ((show f v by rw [← he];exact ⟨r.refl' _,hx⟩).2)

theorem shared_component {ω : Finset E} (hp : S.possible j ω)
    (hx : S.row x < j) (hy : j ≤ S.row v)
    (hk : S.row u = j) (h : links P.ends ω x v) :
    links P.ends ω x u := by
  obtain ⟨z,hz,hz'⟩ := crossing hx hy h
  have hh := Full.mono hp (links_mono P.ends (filter_subset _ _))
  exact (links P.ends ω).trans' hz' (hh hz hk)

end Quench.FK.Slices
end
