import Kpz.ThermalRegister.CutComparison
import Kpz.ThermalRegister.CutSwap

/-!
# Isometry of the two embeddings

A bounded sequence of tests at a fixed distance from the cut need
not have a limiting expectation. Even then its expectation changes
by a quantity tending to zero under either inclusion. In particular
the GNS pairings agree whenever the limits exist.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Filter
open scoped Topology

abbrev CutSeries (α : Type) (d : ℕ) := ∀ n, Joint α d (edges n+1)

structure LocalCut (A : CutSeries α d) : Prop where
  support : ∃ r, ∀ᶠ n in atTop, Middle n r (A n)
  bound : ∃ D : ℝ, ∀ᶠ n in atTop, ‖A n‖ ≤ D

variable {A D : CutSeries α d} {r t : ℕ}

lemma Middle.weaken {X : Joint α d (edges n+1)} (h : Middle n r X) (ht : r ≤ t) :
    Middle n t X := by
  intro b j hj
  apply h b
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hj ⊢ <;> omega

lemma LocalCut.mul (ha : LocalCut A) (hd : LocalCut D) :
    LocalCut (fun n => A n * D n) := by
  obtain ⟨r,hr⟩ := ha.support
  obtain ⟨t,ht⟩ := hd.support
  obtain ⟨B,hB⟩ := ha.bound
  obtain ⟨C,hC⟩ := hd.bound
  refine ⟨⟨max r t,?_⟩,⟨B*C,?_⟩⟩
  · filter_upwards [hr,ht] with n h h'
    exact (h.weaken (le_max_left r t)).mul (h'.weaken (le_max_right r t))
  · filter_upwards [hB,hC] with n h h'
    exact (norm_mul_le _ _).trans (mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h))

lemma LocalCut.adjoint (ha : LocalCut A) : LocalCut (fun n => (A n)ᴴ) := by
  obtain ⟨r,hr⟩ := ha.support
  obtain ⟨B,hB⟩ := ha.bound
  refine ⟨⟨r,hr.mono (fun _ h => h.adjoint)⟩,⟨B,?_⟩⟩
  simpa only [Matrix.l2_opNorm_conjTranspose] using hB

lemma head_unit (R : Gate α d) (k : ℕ) :
    (R.Uk (r:=n) k)ᴴᴴ * (R.Uk k)ᴴ = 1 := by
  rw [conjTranspose_conjTranspose,(R.Uk_unitary k).2]

lemma turnBy_norm {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hu : Uᴴ * U = 1) (X : Matrix ι ι ℂ) : ‖turnBy U X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le (turnHom U hu) X

end Auxiliary

namespace Train

open Filter
open scoped Topology

variable [NeZero d] {η : Bond d} [Nonempty α] [Nonempty γ]
    (T : Train η R) (W : Train η S)

theorem limit_right (β : ℝ) {A : CutSeries γ d} (h : LocalCut A) :
    Tendsto (fun n => gibbs ((T.combine W).cut (edges n) (n+2)) β
        (includeRight R (n+2) (A n)) - gibbs (W.cut (edges n) (n+2)) β (A n))
      atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := h.support
  obtain ⟨B,hB⟩ := h.bound
  let D : CutSeries γ d := fun n => turnBy (S.Uk (n+2))ᴴ (A n)
  have he := remove_opposite η β true (fun n => T.local_term (edges n) true)
    (fun n => W.local_term (edges n) false) (A:=D) (r:=r)
    (hr.mono fun n hn => hn.head S (by omega))
    (hB.mono fun n hn => (turnBy_norm (head_unit S _) _).trans hn)
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  rw [T.gibbs_right W hk,turnBy_gibbs (head_unit S (n+2))
    β (W.cut _ _) _,W.cut_incoming]
  rfl

theorem limit_left (β : ℝ) {A : CutSeries α d} (h : LocalCut A) :
    Tendsto (fun n => gibbs ((T.combine W).cut (edges n) (n+2)) β
        (includeLeft S (n+2) (A n)) - gibbs (T.cut (edges n) (n+2)) β (A n))
      atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := h.support
  obtain ⟨B,hB⟩ := h.bound
  let D : CutSeries α d := fun n => turnBy (tailRow R (n+2)) (A n)
  have he := remove_opposite η β false (fun n => W.local_term (edges n) false)
    (fun n => T.local_term (edges n) true) (A:=D) (r:=r)
    (hr.mono fun n hn => hn.tail R (by omega))
    (hB.mono fun n hn => (turnBy_norm (tail_unit R _).1 _).trans hn)
  refine he.congr' (Eventually.of_forall fun n => ?_)
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  dsimp only
  rw [T.gibbs_left W hk,turnBy_gibbs (tail_unit R (n+2)).1 β (T.cut _ _) _,T.cut_outgoing hk,
    ← relabel_gibbs (Equiv.prodComm α γ) (T.opposite W _),opposite,map_add,map_add,
    swap_right,swap_left,swap_left,add_right_comm]
  simp only [free,relabel_site,D]


theorem pair_right (β : ℝ) {A D : CutSeries γ d} (h : LocalCut A) (h' : LocalCut D) :
    Tendsto (fun n => gibbs ((T.combine W).cut (edges n) (n+2)) β
        ((includeRight R (n+2) (D n))ᴴ * includeRight R (n+2) (A n)) -
          gibbs (W.cut (edges n) (n+2)) β ((D n)ᴴ * A n)) atTop (𝓝 0) := by
  simpa only [map_mul,show ∀ n, includeRight R (n+2) (D n)ᴴ =
      (includeRight R (n+2) (D n))ᴴ from fun n => map_star _ _]
    using T.limit_right W β (h'.adjoint.mul h)

theorem pair_left (β : ℝ) {A D : CutSeries α d} (h : LocalCut A) (h' : LocalCut D) :
    Tendsto (fun n => gibbs ((T.combine W).cut (edges n) (n+2)) β
        ((includeLeft S (n+2) (D n))ᴴ * includeLeft S (n+2) (A n)) -
          gibbs (T.cut (edges n) (n+2)) β ((D n)ᴴ * A n)) atTop (𝓝 0) := by
  simpa only [map_mul,show ∀ n, includeLeft S (n+2) (D n)ᴴ =
      (includeLeft S (n+2) (D n))ᴴ from fun n => map_star _ _]
    using T.limit_left W β (h'.adjoint.mul h)

end Train
end Kpz.ThermalTransport
