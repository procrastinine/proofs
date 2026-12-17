import Kpz.ThermalCurrent.VertexRayFixed

/-!
# Detecting a line from a vector killed on all zero coordinates

Knowing this property for differences suffices. Doubled axes kill by
the ternary bound, and commutation recovers all sums. In either
direction of any root, the generator must then preserve the chosen
row or annihilate the other column. This forces a nonzero inner
product with every nonzero column in the space.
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

variable {i j a b : Fin n} {k l p : J} {y z : Matrix (Fin d) Unit ℂ}
    (D : SymplecticFrame U δ) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fundamental n δ r) x)

lemma bracket_zero (H : RootFrame U ρ) (hc : U.N k l p ≠ 0)
    (hk : U.E k * y = 0) (hl : U.E l * y = 0) : U.E p * y = 0 := by
  have he := congrArg (fun M : One d => M * y) (Reduction.root_commutator H hc)
  rw [ad_apply,Matrix.sub_mul,Matrix.mul_assoc,hl,Matrix.mul_zero,
    Matrix.mul_assoc,hk,Matrix.mul_zero,sub_self,Matrix.smul_mul] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc)

variable [NeZero n]

include D H hx

private lemma sum_zero (hy : FixedColumn U δ r η y) (ht : AllZeros U δ η y)
    (ha : η a = 0) (hb : η b = 0) (hk : U.rootWeight k = Pi.single a δ + Pi.single b δ) :
    U.E k*y = 0 := by
  wlog hab : a ≤ b generalizing a b
  · exact this hb ha (by rw [hk,add_comm]) (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | h
  · exact D.long_zero H hx hy ha hk
  obtain ⟨l,hl⟩ := D.differences _ _ h
  obtain ⟨p,hp⟩ := D.long b
  exact bracket_zero H (D.bracket_plus H h hl hp hk) (ht h ha hb hl) (D.long_zero H hx hy hb hp)

lemma terminal (hy : FixedColumn U δ r η y) (ht : AllZeros U δ η y) (k : J)
    (h : ∀ a, U.rootWeight k a ≠ 0 → η a = 0) :
    U.E k*y = 0 ∧ U.F k*y = 0 := by
  have hd := D.pos
  have he : U.E k*y = 0 := by
    obtain ⟨a,b,hk|hk⟩ := D.roots k
    · apply D.sum_zero H hx hy ht _ _ hk
      · apply h
        rw [hk,Pi.add_apply,Pi.single_eq_same,Pi.single_apply]
        split <;> linarith
      apply h
      rw [hk,Pi.add_apply,Pi.single_eq_same,Pi.single_apply]
      split <;> linarith
    have hl := D.ordered H hk
    exact ht hl (h _ (by simp [hk,hl.ne,hd.ne'])) (h _ (by simp [hk,hl.ne.symm,hd.ne'])) hk
  refine ⟨he,hy.lower_zero H (Finset.sum_eq_zero ?_) he⟩
  intro a _
  rcases eq_or_ne (U.rootWeight k a) 0 with e|e
  · rw [e,zero_mul]
  rw [h a e,mul_zero]

open Extreme

theorem detect (hy : FixedColumn U δ r η y) (ht : AllZeros U δ η y)
    (hz : FixedColumn U δ r η z) : yᴴ*z ≠ 0 := by
  have : Nonempty J := ⟨(D.long 0).choose⟩
  have hp := H.positive.ne'
  refine overlap (V:=V) (fun he => hy.ne (by
    simpa using congrArg Matrix.conjTranspose he)) hz.ne ?_
  apply send_span (U:=U) hp
  · intro a
    rw [SiteRay.self_cartan U hp]
    exact Submodule.mem_sup_left ⟨η a,by
      simpa only [Matrix.conjTranspose_mul,U.herm,Matrix.conjTranspose_smul,
        Complex.star_def,Complex.conj_ofReal] using congrArg Matrix.conjTranspose (hy.eigen a)⟩
  · intro k
    rw [SiteRay.self_raise U hp]
    by_cases he : U.E k*z = 0
    · exact Submodule.mem_sup_right ⟨U.root k,he⟩
    have hf : U.F k*y = 0 := by
      by_contra hn
      exact hn (D.terminal H hx hy ht k (fun _ ha => D.simultaneous H hx hz hy he hn ha)).2
    exact Submodule.mem_sup_left ⟨0,by
      simpa [RootBrackets.F] using congrArg Matrix.conjTranspose hf⟩
  intro k
  rw [SiteRay.self_raise U hp]
  by_cases hf : U.F k*z = 0
  · exact Submodule.mem_sup_right ⟨lieImage_star (U.root k),hf⟩
  have he : U.E k*y = 0 := by
    by_contra hn
    exact hn (D.terminal H hx hy ht k (fun _ ha => D.simultaneous H hx hy hz hn hf ha)).1
  exact Submodule.mem_sup_left ⟨0,by simpa using congrArg Matrix.conjTranspose he⟩

end SymplecticFrame
end Kpz.ThermalCurrent
