module

public import Quench.Network.Dual
public import Quench.Network.Mesh

/-!
# Conservation of total residue is the only obstruction to transport
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R

variable {P : Network J E} [Fintype E] {Y : Type*} {f : (J → ZMod Q) → Y}

omit [NeZero Q] [Fintype J] in
theorem at_site (hc : P.Connected)
    (hf : ∀ e, 0 < P.exchange e → ∀ (u : R) (k : X), f (k+move (P.ends e) u) = f k)
    (i j : J) (k : X) (u : R) :
    f (k+Pi.single i u) = f (k+Pi.single j u) := by
  let g (i : J) (k : X) (u : R) := f (k+Pi.single i u)
  have hh : links P.ends (univ.filter fun e => 0 < P.exchange e) ≤ Setoid.ker g := by
    refine links_le.mpr fun e he => ?_
    change g (P.ends e).1 = g (P.ends e).2
    funext a b
    have hw := hf e (mem_filter.mp he).2 b (a+Pi.single (P.ends e).2 b)
    rw [move,show a + Pi.single (P.ends e).2 b +
      (Pi.single (P.ends e).1 b - Pi.single (P.ends e).2 b) =
        a + Pi.single (P.ends e).1 b by abel] at hw
    exact hw
  have h : g i = g j := hh (hc i j)
  exact congrFun (congrFun h k) u

omit [NeZero Q] in
theorem collect (hc : P.Connected)
    (hf : ∀ e, 0 < P.exchange e → ∀ (u : R) (k : X), f (k+move (P.ends e) u) = f k)
    (j : J) (k : X) :
    f k = f (Pi.single j (total k)) := by
  have h (A : Finset J) (l : X) : f (l + ∑ i ∈ A, Pi.single i (k i)) =
      f (l + Pi.single j (∑ i ∈ A, k i)) := by
    induction A using Finset.induction_on generalizing l with
    | empty => simp
    | @insert i A hi ih =>
      rw [sum_insert hi,sum_insert hi,Pi.single_add,← add_assoc,ih,add_right_comm,
        at_site hc hf i j]
      rw [add_right_comm,add_assoc]
  simpa only [univ_sum_single,zero_add,total] using h univ 0

omit [NeZero Q] in
theorem along [Nonempty J] (hc : P.Connected)
    (hf : ∀ e, 0 < P.exchange e → ∀ (u : R) (k : X), f (k+move (P.ends e) u) = f k)
    {k l : X} (h : total k = total l) :
    f k = f l := by
  obtain ⟨j⟩ := ‹Nonempty J›
  rw [collect hc hf j k,collect hc hf j l,h]

end Quench.FK.Network.Fourier
end
