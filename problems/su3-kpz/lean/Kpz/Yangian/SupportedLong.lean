import Kpz.Yangian.SupportedBalance

/-!
# Long supported nodes have mark one

If a long supported node had higher mark, a minimal root of degree
two would split into this node and a positive root of negative
pairing with it. Evaluating the scalar identity on the long simple
root then makes its first term strictly positive and all remaining
terms nonnegative.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

variable {s : J}

lemma long_pairing_lower (fr : RootFrame R ρ)
    (hs : R.rootWeight s ⬝ᵥ R.rootWeight s = 2)
    (hint : ∀ j, ∃ n : ℤ, 2 * (R.rootWeight s ⬝ᵥ R.rootWeight j) =
      n * (R.rootWeight s ⬝ᵥ R.rootWeight s)) (z : J) :
    -1 ≤ R.values (R.rootWeight s) z := by
  obtain ⟨n,hn⟩ := hint z
  have ha : R.rootWeight s + R.rootWeight z ≠ 0 := by
    obtain ⟨u,hu⟩ := fr.chamber
    intro h
    have hp : 0 < u ⬝ᵥ (R.rootWeight s + R.rootWeight z) := by
      rw [dotProduct_add]
      exact add_pos (hu s) (hu z)
    rw [h,dotProduct_zero] at hp
    exact hp.false
  have hq : 0 < (R.rootWeight s + R.rootWeight z) ⬝ᵥ (R.rootWeight s + R.rootWeight z) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.mp ha))
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (R.rootWeight z)
    (R.rootWeight s)] at hq
  rw [hs] at hn
  have h : (-2:ℝ) < (n:ℝ) := by linarith [fr.short z]
  have h' : (-2:ℤ) < n := by exact_mod_cast h
  have h'' : (-1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show (-1:ℤ) ≤ n by omega)
  change -1 ≤ R.rootWeight s ⬝ᵥ R.rootWeight z
  linarith

lemma long_pairing_negative (fr : RootFrame R ρ)
    (hs : R.rootWeight s ⬝ᵥ R.rootWeight s = 2)
    (hg : R.N s c γ ≠ 0) : R.values (R.rootWeight s) c < 0 := by
  have h := fr.short γ
  rw [RootBasis.weight_add hg,add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm (R.rootWeight c) (R.rootWeight s)] at h
  have hp : 0 < R.rootWeight c ⬝ᵥ R.rootWeight c := R.root_length c
  change R.rootWeight s ⬝ᵥ R.rootWeight c < 0
  linarith

open SymmetricSquare

theorem HighestWeight.long_bound (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (hc : R.Commuting) (hi : 0 < f i)
    (hs : R.rootWeight (D.α i) ⬝ᵥ R.rootWeight (D.α i) = 2)
    (hlong : ∀ z, -1 ≤ R.values (R.rootWeight (D.α i)) z) (a : J) : D.m i a ≤ 1 := by
  have : Nonempty J := ⟨D.θ⟩
  by_contra h
  have hd := D.le_degree hi a
  obtain ⟨γ,m,_⟩ := D.minimal_pair fr.positive (x:=a) (f:=f) (by omega)
  obtain ⟨j,c,hg⟩ := m.has_split fr.positive
  obtain ⟨l,hl,ha,_⟩ := D.degree_one (m.split _ _ hg).1
  have he : i = j := by
    rw [H.unique_supported fr hc hl hi] at ha
    by_contra hn
    rw [D.other _ _ hn] at ha
    omega
  subst j
  let u := R.rootWeight (D.α i)
  have h₁ : R.values u (D.α i) = 2 := hs
  have h₂ : R.values u c < 0 := long_pairing_negative fr hs hg
  have h₃ : 0 < D.pairing f (D.α i) := SimpleRoots.pairing_pos hi (by rw [D.self]; norm_num)
  have hp : 0 < (R.values u (D.α i) - R.values u c) *
      (2 * D.pairing f (D.α i) - R.values u c) :=
    mul_pos (by linarith) (by linarith)
  have hq : 0 ≤ ∑ z, ∑ b, SymmetricSquare.cost D f (R.values u) (D.α i) c z b := by
    refine Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun b _ => ?_
    have hz : -1 ≤ R.values u z := hlong z
    unfold SymmetricSquare.cost
    split
    · exact mul_nonneg (by linarith) (sq_nonneg _)
    exact le_rfl
  exact (add_pos_of_pos_of_nonneg hp hq).ne' (balance m H fr hc hi hg u)

lemma equal_length_lower (fr : RootFrame R ρ)
    (he : ∀ j, R.rootWeight j ⬝ᵥ R.rootWeight j = 2) (s z : J) :
    -1 ≤ R.values (R.rootWeight s) z := by
  have : Nonempty J := ⟨s⟩
  by_cases hn : R.values (R.rootWeight s) z < 0
  · obtain ⟨j,hj⟩ := RootBasis.add_of_negative fr.positive (fr.faithful s) (fr.faithful z) hn
    have h := he j
    rw [RootBasis.weight_add hj,add_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_comm (R.rootWeight z) (R.rootWeight s)] at h
    change -1 ≤ R.rootWeight s ⬝ᵥ R.rootWeight z
    linarith [he s,he z]
  linarith

theorem HighestWeight.long_mark (H : D.HighestWeight f v)
    (fr : RootFrame R ρ) (hc : R.Commuting) (hi : 0 < f i)
    (hs : R.rootWeight (D.α i) ⬝ᵥ R.rootWeight (D.α i) = 2)
    (hint : ∀ j, ∃ n : ℤ, 2 * (R.rootWeight (D.α i) ⬝ᵥ R.rootWeight j) =
      n * (R.rootWeight (D.α i) ⬝ᵥ R.rootWeight (D.α i))) :
    D.m i D.θ = 1 :=
  le_antisymm (H.long_bound fr hc hi hs (long_pairing_lower fr hs hint) _) (D.highest i)

end Kpz.Yangian.SimpleRoots

