import Kpz.ThermalCurrent.VertexRayActions

/-!
# The single-grade criterion for every symplectic fundamental

The last cominuscule grading works for the entire column family.
Only the fixed root matrices and one highest column are used. The
physical branching, its multiplicities and the auxiliary family do
not require a primitive-form model.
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

include D H hx

lemma raised (hy : SiteRay.LeviMatrix U (fun _ => δ) η Y)
    (hk : U.rootWeight k = Pi.single i δ + Pi.single j δ)
    (hs : 0 ≤ η i + η j) : U.E k * Y = 0 := by
  rcases lt_or_ge 0 (η i) with hi | hi
  · exact D.no_raise H hx hy hk (.inl hi)
  rcases lt_or_ge 0 (η j) with hj | hj
  · exact D.no_raise H hx hy (hk.trans (add_comm _ _)) (.inl hj)
  rcases le_total i j with h|h
  · exact D.zero_pair H hx hy h hk (by linarith)
  exact D.zero_pair H hx hy h (hk.trans (add_comm _ _)) (by linarith)

lemma lowered (hy : SiteRay.LeviMatrix U (fun _ => δ) η Y)
    (hk : U.rootWeight k = Pi.single i δ + Pi.single j δ)
    (hs : η i + η j ≤ 0) : U.F k * Y = 0 := by
  have : Nonempty J := ⟨k⟩
  rcases lt_or_ge (η i) 0 with hi | hi
  · exact D.no_lower H hx hy hk hi
  rcases lt_or_ge (η j) 0 with hj | hj
  · exact D.no_lower H hx hy (hk.trans (add_comm _ _)) hj
  have hh : η i + η j = 0 := by linarith
  apply (StringWeight.dominant H hy.weight hy.ne (D.raised H hx hy hk hh.ge)).2
  rw [hk,add_dotProduct,single_dotProduct,single_dotProduct,← mul_add,hh,mul_zero]

theorem common : SiteRay.CommonSigns U (fun _ => δ) := by
  intro η ξ X Y hX hY he k
  obtain ⟨i,j,h|h⟩ := D.roots k
  · rcases signs D.pos (D.antitone H hX) (D.antitone H hY)
      (D.ternary H hx hX.weight hX.ne) (D.ternary H hx hY.weight hY.ne) he i j
      with ⟨hi,hj⟩|⟨hi,hj⟩
    · exact Or.inl ⟨D.raised H hx hX h hi,D.raised H hx hY h hj⟩
    exact Or.inr ⟨D.lowered H hx hX h hi,D.lowered H hx hY h hj⟩
  have hk : U.values (fun _ => δ) k = 0 :=
    show (fun _ => δ) ⬝ᵥ U.rootWeight k = 0 by rw [h,grade_minus]
  exact Or.inl ⟨hX.killed k hk,hY.killed k hk⟩

theorem site : ∃ m : ℕ, ∃ ν : Fin (m+1) → Fin n → ℝ,
    SiteRay U (fun _ => δ) ρ ν :=
  SiteRay.of_signs H hx D.full D.grading D.normal (D.common H hx)

end SymplecticFrame
end Kpz.ThermalCurrent
