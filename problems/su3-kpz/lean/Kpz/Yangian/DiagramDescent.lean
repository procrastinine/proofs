import Kpz.Yangian.DiagramReflection

/-!
# A simple root of each length

Reflection at a simple root preserves every other positive root.
A positive root that is not simple has a positive pairing with
some simple root. Reflecting at that root lowers the height, so
each root has the same length as a simple root.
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

lemma only_node (D : SimpleRoots R K) (hV : 0 < V.cT) (i : K) (a : J)
    (hn : ∀ j, j ≠ i → D.m j a = 0) : a = D.α i := by
  rcases D.simple_or_lower hV a with ⟨j,hj⟩|⟨j,b,hb⟩
  · by_cases h : j = i
    · exact hj.trans (congrArg D.α h)
    have := hn j h
    rw [hj,D.self] at this
    contradiction
  have he : j = i := by
    by_contra h
    have := hn j h
    rw [D.sum _ _ _ hb j,D.self] at this
    omega
  subst j
  have hl : D.height b < D.height a := by rw [D.height_add hb,D.height_one]; omega
  have hk : ∀ j, j ≠ i → D.m j b = 0 := by
    intro j hj
    have := hn j hj
    rw [D.sum _ _ _ hb j] at this
    omega
  rw [D.only_node hV i b hk] at hb
  exact (hb (by linarith [R.anti (D.α i) (D.α i) a])).elim
termination_by D.height a

lemma reflect_other (D : SimpleRoots R K) (fr : RootFrame R ρ)
    (ha : a ≠ D.α i) {t : ℝ} (hw : R.rootOrZero (R.rootWeight a - t • R.rootWeight (D.α i))) :
    ∃ b, R.rootWeight b = R.rootWeight a - t • R.rootWeight (D.α i) := by
  have : Nonempty J := ⟨a⟩
  obtain ⟨j,hj,h⟩ : ∃ j, j ≠ i ∧ 0 < D.m j a := by
    by_contra! hn
    exact ha (D.only_node fr.positive i a fun j hj => Nat.eq_zero_of_le_zero (hn j hj))
  obtain ⟨w,hw'⟩ := D.values_node fr j
  have hval (b : J) : w ⬝ᵥ R.rootWeight b = D.m j b := hw' b
  have hp : 0 < w ⬝ᵥ (R.rootWeight a - t • R.rootWeight (D.α i)) := by
    rw [dotProduct_sub,dotProduct_smul,hval,hval,D.other _ _ hj,Nat.cast_zero,smul_zero,sub_zero]
    exact_mod_cast h
  rcases hw with he|⟨b,he⟩|⟨b,he⟩
  · rw [he,dotProduct_zero] at hp
    exact hp.false.elim
  · exact ⟨b,he.symm⟩
  rw [he,dotProduct_neg,hval] at hp
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg _)) hp).elim

lemma reflect_height (D : SimpleRoots R K) (fr : RootFrame R ρ)
    {t : ℝ} (he : R.rootWeight b = R.rootWeight a - t • R.rootWeight (D.α i)) :
    (D.height b:ℝ) = D.height a - t := by
  obtain ⟨w,hw⟩ := D.values_of_labels fr (fun _ => 1)
  have ht (c : J) : w ⬝ᵥ R.rootWeight c = D.height c := by
    change R.values w c = _
    simpa [height] using hw c
  rw [← ht b,he,dotProduct_sub,dotProduct_smul,ht a,ht (D.α i),D.height_one,
    Nat.cast_one,smul_eq_mul,mul_one]

lemma descend (D : SimpleRoots R K) (fr : RootFrame R ρ) (a : J)
    (ha : ∀ i, a ≠ D.α i) :
    ∃ (i : K) (n : ℤ) (b : J), 0 < n ∧ D.height b < D.height a ∧
      2 * (R.rootWeight (D.α i) ⬝ᵥ R.rootWeight a) =
        (n:ℝ) * (R.rootWeight (D.α i) ⬝ᵥ R.rootWeight (D.α i)) ∧
      R.rootWeight b = R.rootWeight a - (n:ℝ) • R.rootWeight (D.α i) := by
  have hp := R.root_length a
  rw [D.coordinates a,R.values_sum] at hp
  obtain ⟨i,hi⟩ : ∃ i, 0 < R.rootWeight (D.α i) ⬝ᵥ R.rootWeight a := by
    by_contra! hn
    apply hp.not_ge
    exact Finset.sum_nonpos fun j _ => by
      rw [R.values_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hn j)
  obtain ⟨n,hn,hw⟩ := reflect_root fr (D.α i) a
  obtain ⟨b,hb⟩ := D.reflect_other fr (ha i) hw
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_left (hn ▸ mul_pos two_pos hi)
    (R.root_length (D.α i)).le
  have hl : (D.height b:ℝ) < D.height a := by rw [D.reflect_height fr hb]; linarith
  exact ⟨i,n,b,by exact_mod_cast hn',by exact_mod_cast hl,hn,hb⟩

lemma simple_length (D : SimpleRoots R K) (fr : RootFrame R ρ) (a : J) :
    ∃ i, R.rootWeight (D.α i) ⬝ᵥ R.rootWeight (D.α i) = R.rootWeight a ⬝ᵥ R.rootWeight a := by
  by_cases h : ∃ i, a = D.α i
  · obtain ⟨i,rfl⟩ := h
    exact ⟨i,rfl⟩
  obtain ⟨i,n,b,_,hl,hn,hb⟩ := D.descend fr a (not_exists.mp h)
  obtain ⟨j,hj⟩ := D.simple_length fr b
  exact ⟨j,hj.trans (by rw [hb,reflected_square hn])⟩
termination_by D.height a

lemma long_simple (D : SimpleRoots R K) (fr : RootFrame R ρ) :
    ∃ i, R.rootWeight (D.α i) ⬝ᵥ R.rootWeight (D.α i) = 2 := by
  obtain ⟨i,hi⟩ := D.simple_length fr D.θ
  exact ⟨i,hi.trans D.grading.two⟩

end Kpz.Yangian.SimpleRoots

