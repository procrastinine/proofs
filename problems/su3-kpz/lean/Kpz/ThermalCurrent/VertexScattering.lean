import Kpz.ThermalCurrent.VertexStep

/-!
# From the one-sweep gap to all sparse differences

A sparse adjoint gap is needed only when the support stays small.
For the remainder with an unrestricted prefix, the diagonal
term is contractive by unitarity alone.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

variable {D M : ℝ}


variable [NeZero d] [Nonempty α] {Q : Fin N → Obs d n}
   {g r θ μ : ℝ} {F B P L : Finset (Fin n)} {m : ℕ}

variable {J : ℕ}

theorem LocalRules.near_step (hr : LocalRules R g r) (hR : SpinRotation R V)
    (hQ : Adjoint V Q) (hx : ∀ a, OnSites B (Q a))
    (hb : Disjoint B S) (hsize : (B ∪ S).card ≤ m) (hμ : r * (m*g) ≤ μ)
    (hu : U ⊆ S) (k : ℕ) (hθ : 0 ≤ θ) (hgap : Gap R V m θ) :
    envelope R Q B S U (k+1) ≤ diffStep θ μ (envelope R Q B) S U k := by
  have hh : ∀ a, ‖sweep R (B ∪ (S \ U))
      (traceSites U (mixed B S (power R (Q a) k)))‖ ≤ θ * envelope R Q B S U k :=
    hgap _ ((card_le_card (union_subset_union (subset_refl _) sdiff_subset)).trans hsize) _
      (hQ.projected hR B S U k) (fun a => projected_support (hx a) R S U k) _
      (envelope_nonneg ..) (envelope_le R Q B S U k)
  simpa only [union_empty] using hr.step (B:=B) (P:=∅)
    (by simpa only [union_empty] using hx) (by simp) (by simpa only [union_empty] using hb)
    hsize hμ hu k hθ (by simpa only [union_empty] using hh)

theorem LocalRules.far_step (hr : LocalRules R g r)
    (hx : ∀ a, OnSites B (Q a)) (i : Fin n)
    (hb : Disjoint (B ∪ Iio i) S) (hsize : (B ∪ S).card ≤ m) (hμ : r * (m*g) ≤ μ)
    (hu : U ⊆ S) (k : ℕ) :
    envelope R Q (B ∪ Iio i) S U (k+1) ≤
      diffStep 1 μ (envelope R Q (B ∪ Iio i)) S U k := by
  refine hr.step (fun a => (hx a).mono subset_union_left) ?_ hb hsize hμ hu k zero_le_one ?_
  · intro j hj l hl
    have ht : i ≤ l := le_of_not_gt (fun h =>
      disjoint_left.mp hb (mem_union_right _ (mem_Iio.mpr h)) hl)
    exact (mem_Iio.mp hj).trans_le ht
  · intro a
    rw [one_mul]
    exact (sweep_bound _ _ _).trans (envelope_le ..)


theorem LocalRules.control_le (hr : LocalRules R g r) (hR : SpinRotation R V)
    (hQ : Adjoint V Q) (hx : ∀ a, OnSites B (Q a)) (hB : B.card ≤ m)
    (hμ : r * ((↑(J+(m+1):ℕ):ℝ)*g) ≤ μ) (hθ : 0 ≤ θ) (hgap : Gap R V (J+(m+1)) θ) :
    Control R Q B J θ μ := by
  have hsize (S : Finset (Fin n)) (hs : S.card ≤ J+1) : (B ∪ S).card ≤ J+(m+1) :=
    (card_union_le _ _).trans (by omega)
  exact ⟨fun S hb hs _ hu k => hr.near_step hR hQ hx hb (hsize S hs) hμ hu k hθ hgap,
    fun i S hb hs _ hu k => hr.far_step hx i hb (hsize S hs) hμ hu k,
    fun _ hE k a => ((hx a).mono hE).power R k⟩

theorem LocalRules.control (hr : LocalRules R g r) (hR : SpinRotation R V)
    (hQ : Adjoint V Q) (hx : ∀ a, OnSites B (Q a)) (hB : B.card ≤ 2)
    (hμ : r * ((↑(J+3:ℕ):ℝ)*g) ≤ μ) (hθ : 0 ≤ θ) (hgap : Gap R V (J+3) θ) :
    Control R Q B J θ μ :=
  hr.control_le hR hQ hx hB hμ hθ hgap

theorem LocalRules.current_control {η : Bond d} {x : ℕ} (hr : LocalRules R g r)
    (hR : SpinRotation R V) (hi : ∀ a, η.Conserves (V.T a)) (hx : x+2 ≤ n)
    (hμ : r * ((↑(J+3:ℕ):ℝ)*g) ≤ μ) (hθ : 0 ≤ θ) (hgap : Gap R V (J+3) θ) :
    Control R (Turn.currents η V n x) (bondSites hx) J θ μ :=
  hr.control hR (current_adjoint hi hx) (current_support η V hx)
    (bondSites_card hx).le hμ hθ hgap

theorem Rules.current_control {η : Bond d} {x : ℕ} (hr : Rules R A g r)
    (hR : Rotates R A V) (hi : ∀ a, η.Conserves (V.T a)) (hx : x+2 ≤ n)
    (hμ : r * ((↑(J+3:ℕ):ℝ)*g) ≤ μ) (hθ : 0 ≤ θ) (hgap : Gap R V (J+3) θ) :
    Control R (Turn.currents η V n x) (bondSites hx) J θ μ :=
  hr.localRules.current_control ⟨A.T,A.herm,hR⟩ hi hx hμ hθ hgap

end Sparse
end Kpz.ThermalCurrent
