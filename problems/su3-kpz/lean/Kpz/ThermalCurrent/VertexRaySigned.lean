import Kpz.ThermalCurrent.VertexRaySpinor

/-!
# The Levi highest lines of the spinor

Against the spinor highest weight the complementary Levi roots are
the differences. They force each highest sign string to start with
all its positive entries. The resulting list has a unique weight
at each grade.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace OddFrame

variable [NeZero n] (D : OddFrame U) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fun _ => 1/2) x)

/-- A signed column with exactly `k` positive entries. -/
def signed (k : Fin (n+1)) (i : Fin n) : ℝ := if i.val < k.val then 1/2 else -1/2

omit [NeZero n] in
private lemma signed_strict :
    StrictMono (fun k : Fin (n+1) => (fun _ => 1/2) ⬝ᵥ signed k) := by
  intro k l hkl
  refine sum_lt_sum ?_ ⟨⟨k.val,by omega⟩,mem_univ _,?_⟩
  · intro i _
    unfold signed
    split_ifs <;> first | omega | norm_num
  unfold signed
  norm_num [hkl]

include D H

lemma antitone (hz : SiteRay.LeviMatrix U (fun _ => 1/2) η X) : Antitone η := by
  have : Nonempty J := ⟨(D.short 0).choose⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl|hl
  · exact le_rfl
  obtain ⟨k,hk⟩ := D.differences _ _ hl
  have he : U.values (fun _ => 1/2) k = 0 := (show (fun _ => 1/2) ⬝ᵥ U.rootWeight k = 0 by
    rw [hk,dotProduct_sub,dotProduct_single,dotProduct_single,sub_self])
  have hh := (StringWeight.dominant H hz.weight hz.ne (hz.killed k he)).1
  rw [hk,sub_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul,sub_nonneg] at hh
  exact hh

include hx

lemma label (hz : SiteRay.LeviMatrix U (fun _ => 1/2) η X) :
    ∃ k : Fin (n+1), η = signed k := by
  have ha := D.antitone H hz
  have hs := D.entries H hx hz.weight hz.ne
  by_cases hn : ∃ i, η i = -1/2
  · obtain ⟨i,hi,hm⟩ := Finset.exists_min_image
      (univ.filter (fun i => η i = -1/2)) Fin.val (by simpa [Finset.Nonempty] using hn)
    have he := (mem_filter.mp hi).2
    refine ⟨⟨i.val,by omega⟩,?_⟩
    funext j
    simp only [signed]
    split
    next h =>
      exact (hs j).resolve_right fun e => (not_le.mpr h) (hm _ (mem_filter.mpr ⟨mem_univ _,e⟩))
    next h =>
      rcases hs j with h|h
      · linarith [ha (show i ≤ j by omega)]
      exact h
  refine ⟨Fin.last n,?_⟩
  funext i
  simpa [signed] using (hs i).resolve_right fun hi => hn ⟨i,hi⟩

theorem table (η : Fin n → ℝ) (hη : 0 < Module.finrank ℂ
    (U.leviHighest U.H U.E (fun _ => 1/2) η)) : ∃ k : Fin (n+1), η = signed k := by
  have : Nonempty J := ⟨(D.short 0).choose⟩
  obtain ⟨z,hz,hzne⟩ := Branching.nonzero hη
  exact D.label H hx (SiteRay.square_column H.positive.ne'
    (SiteRay.self_column H.positive.ne' hz hzne))

lemma common : SiteRay.CommonSigns U (fun _ => 1/2) := by
  intro η ξ X Y hX hY he j
  obtain ⟨k,rfl⟩ := D.label H hx hX
  obtain ⟨l,rfl⟩ := D.label H hx hY
  obtain rfl := signed_strict.injective he
  have hi : ∃ i, U.rootWeight j i = 1 := by
    rcases D.roots j with ⟨a,ha⟩ | ⟨a,b,hab,he⟩
    · exact ⟨a,by simp [ha]⟩
    refine ⟨a,?_⟩
    rcases he with h|h <;> simp [h,hab.ne]
  obtain ⟨i,hi⟩ := hi
  rcases D.entries H hx hX.weight hX.ne i with hp|hp
  · have kill {Z : One d} (hz : U.HasWeight Z (signed k)) : U.E j * Z = 0 := by
      by_contra h
      have hh := (abs_le.mp (D.bound H hx (StringWeight.step (U.adjoint_raise j) hz) h i)).2
      rw [Pi.add_apply,hp,hi] at hh
      norm_num at hh
    exact Or.inl ⟨kill hX.weight,kill hY.weight⟩
  have kill {Z : One d} (hz : U.HasWeight Z (signed k)) : U.F j * Z = 0 := by
    by_contra h
    have hh := (abs_le.mp (D.bound H hx (hz.lower j) h i)).1
    rw [Pi.sub_apply,hp,hi] at hh
    norm_num at hh
  exact Or.inr ⟨kill hX.weight,kill hY.weight⟩

end OddFrame
end Kpz.ThermalCurrent
