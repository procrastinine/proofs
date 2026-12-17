import Kpz.ThermalCurrent.VertexRayOrdered

/-!
# Root operators on primitive symplectic weights

A positive coordinate cannot be raised and a negative one cannot
be lowered. At a pair of zero coordinates the long-root operator
and a Levi raising operator both vanish. Their bracket supplies
the missing short-root vanishing, including its adjoint by the
rank-one string formula.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir Kpz.Yangian.Columns
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace SymplecticFrame

variable [NeZero n] {i j : Fin n} {k : J}
    (D : SymplecticFrame U δ) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fundamental n δ r) x)
    (hy : SiteRay.LeviMatrix U (fun _ => δ) η Y)

include D H hx hy

lemma no_raise (hk : U.rootWeight k = Pi.single i δ + Pi.single j δ)
    (hs : 0 < η i ∨ i = j ∧ 0 ≤ η i) : U.E k * Y = 0 := by
  have hd := D.pos
  by_contra hn
  have hp := D.ternary H hx (StringWeight.step (U.adjoint_raise k) hy.weight) hn i
  rw [hk,Pi.add_apply,Pi.add_apply,Pi.single_eq_same,Pi.single_apply] at hp
  split at hp
  · rcases hp with h|h|h <;> rcases hs with h'|⟨_,h'⟩ <;> linarith
  next hj =>
    rcases hs with h' | ⟨e,_⟩
    · rcases hp with h|h|h <;> linarith
    exact hj e

lemma no_lower (hk : U.rootWeight k = Pi.single i δ + Pi.single j δ)
    (hs : η i < 0) : U.F k * Y = 0 := by
  have hd := D.pos
  by_contra hn
  have hp := D.ternary H hx (hy.weight.lower k) hn i
  rw [hk,Pi.sub_apply,Pi.add_apply,Pi.single_eq_same,Pi.single_apply] at hp
  split at hp <;> rcases hp with h|h|h <;> linarith

lemma zero_pair (hij : i ≤ j)
    (hk : U.rootWeight k = Pi.single i δ + Pi.single j δ)
    (hs : η j = 0) : U.E k * Y = 0 := by
  have : Nonempty J := ⟨k⟩
  rcases hij.eq_or_lt with rfl | h
  · exact D.no_raise H hx hy hk (.inr ⟨rfl,hs.ge⟩)
  obtain ⟨a,ha⟩ := D.differences i j h
  obtain ⟨b,hb⟩ := D.long j
  have h₁ : U.E a * Y = 0 := hy.killed a (show (fun _ => δ) ⬝ᵥ U.rootWeight a = 0 by
    rw [ha,grade_minus])
  have h₂ := D.no_raise H hx hy hb (.inr ⟨rfl,hs.ge⟩)
  have hneg : U.values (U.rootWeight a) b < 0 := by
    change U.rootWeight a ⬝ᵥ U.rootWeight b < 0
    rw [ha,hb,sub_dotProduct,single_dotProduct,single_dotProduct,Pi.add_apply,
      Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne h.ne]
    nlinarith [D.norm]
  have he : U.rootWeight k = U.rootWeight a + U.rootWeight b := by
    rw [ha,hb,hk]; abel
  have hc := RootBasis.add_at H.positive H.distinct (H.faithful a) (H.faithful b) hneg he
  have hm : adM (U.E a) (U.E b) = (U.N a b k:ℂ) • U.E k := by
    rw [U.raise]
    exact sum_eq_single k (fun l _ hl => by
      have hz : U.N a b l = 0 := by
        by_contra hn
        exact hl (H.distinct ((RootBasis.weight_add hn).trans he.symm))
      rw [hz,Complex.ofReal_zero,zero_smul]) (fun hn => (hn (mem_univ _)).elim)
  have he' := congrArg (· * Y) hm
  rw [ad_apply,sub_mul,mul_assoc,h₂,mul_zero,mul_assoc,h₁,mul_zero,
    sub_self,smul_mul_assoc] at he'
  exact (smul_eq_zero.mp he'.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc)

end SymplecticFrame
end Kpz.ThermalCurrent
