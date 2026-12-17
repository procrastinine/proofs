import Kpz.ThermalCurrent.VertexReachSites
import Kpz.ThermalTransport.FreshRun

/-!
# Absorption from triangular charge transport

A gate with no invisible matrix modes absorbs along any sequence of
distinct fresh sites, even in the presence of an arbitrary spectator.
For a quadratic Yangian gate this holds at every real rapidity and
requires no decomposition of the operator space into spin sectors.
The constants here may depend on the chosen gate.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary
open Filter Topology

namespace Reach

variable {ι : Type} {A : ι → Mat α} {g : ι → ℕ} {R : Gate α d}
    {n m : ℕ} {X Y : Mat α}

variable [NeZero d] [Nonempty α]

theorem absorbs (hv : invisible R = ⊥) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ R.Absorbs C c 1 := by
  obtain ⟨c,K,hc,hK,hb⟩ := decay hv
  refine ⟨K,c,hK,hc,fun n l hl M hm => ?_⟩
  rw [div_one]
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le) (hn_nonneg _))
  rw [fresh_list R l hl hm,mul_pow _ (hn M),hn_sq_blkM M]
  simp only [Finset.mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => hb l.length _

theorem Triangular.absorbs {U W : ι → PairM α (Fin d)} (rel : Triangular R A g U W)
    (ha : ∀ i, (A i)ᴴ = A i)
    (hc : ∀ Z, (∀ i, Commute Z (A i)) → ∃ z : ℂ, Z = z • 1)
    (hf : ∀ Z, Commute (auxHom α _ Z) R.R → ∃ z : ℂ, Z = z • 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ R.Absorbs C c 1 :=
  Reach.absorbs (rel.observes ha hc hf)

end Reach

namespace Quadratic
open Kpz.ThermalTransport Kpz.Setting
variable [NeZero d] [Nonempty α]

theorem absorbs (P : Quadratic V α s h) (hv : 0 < V.cT) (u : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ (P.gate u).Absorbs C c 1 :=
  Reach.absorbs (Reach.quadratic_visible P hv u)

theorem fresh (P : Quadratic V α s h) (hv : 0 < V.cT) (u : ℝ) (η : Bond d) (β : ℝ) :
    Fresh η β (P.gate u) := by
  obtain ⟨_,_,_,hc,ha⟩ := P.absorbs hv u
  exact fresh_of_absorbs η β ha hc zero_lt_one

end Quadratic
end Kpz.ThermalCurrent
