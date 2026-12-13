import Kpz.Profile.LimitRepresentation
import Kpz.Profile.LimitScalar

/-!
# Transport through one row in a product register

The finite-row conjugation transports two types of observables.
An auxiliary charge becomes the vector of transferred charge. A
site observable supported up to the cut becomes the image of that
vector under the tracial row. The same statements hold in a larger
register containing spectators.
-/
noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]


variable {X : Family α d} {v : Hs d}

lemma Approaches.extend (h : Approaches X v)
    (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ) (hf : ∀ A, (f A)ᴴ = f Aᴴ) :
    Approaches (fun n => Cut.extend (Cfg d n) f (X n)) v := by
  refine ⟨h.support, h.estimate.congr fun n => ?_⟩
  have he := norm_representation (Cut.extend (Cfg d n) f) (extend_adj _ hf)
    (X n - project α n v)
  rw [map_sub,project,extend_siteHom] at he
  exact he.symm

/-- The row properties used at the cut. The family U acts on the
entire register, whereas the tracial operator T acts on the physical
space alone. -/
structure Boundary (q : Matrix (Fin d) (Fin d) ℂ)
    (T : Hs d →L[ℂ] Hs d) (b : Hs d) (Q : Matrix α α ℂ) (U : Family α d) : Prop where
  unit : ∀ n, (U n)ᴴ * U n = 1
  herm : Qᴴ = Q
  centered : b ∈ H0
  maps_centered : ∀ v, v ∈ H0 → T v ∈ H0
  shift : ∀ v, T (Sh (-1) v) = Sh (-1) (T v)
  balance : qv q 0 - T (qv q 0) = b - Sh (-1) b
  charge : Approaches (fun n => (U n)ᴴ * auxHom α (Cfg d n) Q * U n) b
  site : ∀ v, v ∈ HL (Set.Iic 0) →
    Approaches (fun n => (U n)ᴴ * project α n v * U n) (T v)

theorem single_boundary {G : Gate α d} {Q : Matrix α α ℂ}
    {q : Matrix (Fin d) (Fin d) ℂ} {lam : ℂ} (h : G.ChargeGate Q q lam)
    (hh : Qᴴ = Q) (ht : trace Q = 0) {C c L : ℝ} (ha : G.Absorbs C c L)
    (hc : 0 < c) (hL : 0 < L)
    (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ) (hf : ∀ A, (f A)ᴴ = f Aᴴ) :
    Boundary q G.Trow (G.bn Q 0) (f Q) (fun n => extend (Cfg d n) f G.Ug) := by
  refine ⟨?_,(hf Q).trans (congrArg f hh),bn_centered _ ht _,fun _ => G.Trow_mem_H0,
    G.Trow_Sh _,?_,?_,?_⟩
  · intro n
    rw [extend_adj _ hf,← map_mul,(G.Ug_unitary (r := n)).1,map_one]
  · rw [G.Trow_qv h,zero_sub,bn_translate G Q (-1)]
    abel
  · have e := (charge_approaches h ha hc hL).extend f hf
    simp only [map_mul,extend_auxHom,← extend_adj _ hf] at e
    exact e
  · intro x hx
    have e := (site_approaches G (norm_eq_of_local _ (G.norm_Trow_emb ha hc hL)) hx).extend f hf
    simp only [map_mul,project,extend_siteHom,← extend_adj _ hf] at e
    exact e

end Kpz.Profile.Cut
