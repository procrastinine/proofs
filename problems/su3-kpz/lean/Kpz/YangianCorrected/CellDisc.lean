import Kpz.YangianCorrected.CellBound
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Connected components on a complex disc

The exponential growth allowed per site and the small cost paid
per internal edge are kept separate. This permits summation against
an exponential distribution of cell lengths.
-/

noncomputable section

namespace Kpz.Yangian.Corrected.CellWord

variable {G A I : Type*} [Group G] [NormedRing A]

theorem disc_bound (f : G →* A) (z : I → G × G) (m : I → ℕ)
    (w : List I) {b K a : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hj : ∀ i ∈ w, ‖f (z i).1-1‖ ≤ b ∧ ‖f (z i).1⁻¹‖ ≤ K)
    (hu : ∀ i ∈ w, ‖f (z i).2‖ ≤ Real.exp (a*m i) ∧ ‖f (z i).2⁻¹‖ ≤ Real.exp (a*m i))
    (x : A) :
    ‖linked (action f) (w.map z) x‖ ≤
      (2*b*K)^w.length * Real.exp (2*a*(w.map m).sum) * ‖x‖ := by
  let cost i := 2*b*K*Real.exp (2*a*m i)
  have hm (v : List I) :
      (v.map cost).prod = (2*b*K)^v.length * Real.exp (2*a*(v.map m).sum) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.map_cons,List.prod_cons,ih,List.length_cons,List.map_cons,List.sum_cons,
        pow_succ,Nat.cast_add,mul_add,Real.exp_add]
      unfold cost
      ring
  rw [← hm]
  refine linked_bound (action f) z cost w (fun _ _ => by unfold cost;positivity) ?_ x
  intro i hi y
  obtain ⟨h₁,h₂⟩ := hj i hi
  obtain ⟨h₃,h₄⟩ := hu i hi
  refine (factor f (z i) y).trans ?_
  unfold cost
  rw [show 2*a*m i = a*m i + a*m i by ring,Real.exp_add]
  gcongr

end Kpz.Yangian.Corrected.CellWord
