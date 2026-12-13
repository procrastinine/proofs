module

public import Quench.Bethe.Alternating

/-!
# A binary potential for a balanced orientation

A spin on the second bit is reconstructed up to a common flip.
Fixing one arrow removes the same ambiguity in the reverse direction.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Four

open Matrix FK.Network.Fourier
open scoped Classical

variable {n : ℕ}

theorem gradient_eq (b : Row n) : gradient b = divergence (FK.Network.uniform (finRotate n)) b := by
  funext j
  rw [uniform_divergence,bit_sub]
  rfl

theorem potential [NeZero n] (z : Row n) (hz : total z = 0) :
    ∃ b, z = gradient b := by
  let G := FK.Network.uniform (finRotate n)
  let f : Row n → Prop := fun x => ∃ b, x = divergence G b
  have hi (i : Fin n) (_ : 0 < G.exchange i) (c : Bit) (x : Row n) :
      f (x+move (G.ends i) c) = f x := by
    apply propext
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨b+Pi.single i (-c),?_⟩
      rw [divergence_add,divergence_single,← hb,
        show move (G.ends i) (-c) = -move (G.ends i) c by simp only [move,Pi.single_neg]; abel]
      abel
    · rintro ⟨b,hb⟩
      exact ⟨b+Pi.single i c,by rw [divergence_add,divergence_single,hb]⟩
  have he := along (f := f) (P := G) (ring_connected n) hi
    (k := z) (l := 0) (by simp [hz,show total (0:Row n)=0 by simp [total]])
  simp only [gradient_eq]
  change f z
  rw [he]
  exact ⟨0,by simp [divergence,move]⟩

theorem compatible [NeZero n] {y : Arrows n} (hy : balanced y) :
    ∃ b, horizontal y = gradient b :=
  potential _ (total_horizontal _ hy)

theorem prev_const [NeZero n] {A : Type*} (u : Fin n → A)
    (h : ∀ i, u i = u (prev i)) (j : Fin n) : u j = u 0 := by
  have hs (i : Fin n) : u (finRotate n i) = u i := by
    simpa only [prev,Equiv.symm_apply_apply] using h (finRotate n i)
  obtain _|n := n
  · exact Fin.elim0 j
  obtain ⟨m,hm⟩ := j
  induction m with
  | zero => rfl
  | succ m ih =>
    have he := Nat.lt_of_succ_lt_succ hm
    exact ((finRotate_of_lt he) ▸ hs ⟨m,_⟩).trans (ih (Nat.lt_succ_of_lt he))

theorem pair_equal {a b c d : Bit} (h : a+b+1=c+d+1) : a+c=b+d := by
  rw [bit_eq,bit_pair]
  rw [add_right_cancel h, bit_twice]

theorem determined [NeZero n] {y z : Arrows n} (hv : vertical y = vertical z)
    (hh : horizontal y = horizontal z) (hl : y.1 0 = z.1 0) : y=z := by
  have h (i : Fin n) : y.1 i + z.1 i = y.2 i + z.2 i :=
    pair_equal (a := y.1 i) (b := y.2 i) (c := z.1 i) (d := z.2 i) (congrFun hv i)
  have hi (i : Fin n) : y.1 i + z.1 i = y.1 (prev i) + z.1 (prev i) :=
    (pair_equal (a := y.1 i) (b := y.2 (prev i)) (c := z.1 i) (d := z.2 (prev i))
      (congrFun hh i)).trans (h (prev i)).symm
  have he (i) : y.1 i + z.1 i = 0 :=
    (prev_const (fun j => y.1 j + z.1 j) hi i).trans ((bit_eq _ _).mp hl)
  exact Prod.ext (funext fun j => (bit_eq _ _).mpr (he j))
    (funext fun j => (bit_eq _ _).mpr ((h j).symm.trans (he j)))

end Quench.Bethe.Four
end
