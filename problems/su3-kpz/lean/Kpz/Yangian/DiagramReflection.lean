import Kpz.Yangian.SupportedLong
import Kpz.ThermalCurrent.VertexRootReflection

/-!
# Reflection in a matrix root

Start from a nonzero vector at any root in the adjoint action.
Move first to the end of its string and then back down. Commuting
one raising operator through that string gives its exact length,
hence the reflected weight.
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

open Kpz.ThermalCurrent.Branching

variable {A M : One d} {μ : I → ℝ}

lemma string_last (hV : V.cT ≠ 0)
    (ha : A ∈ lieImage V) (hm : M ∈ lieImage V) (ha' : R.AdjointWeight A μ)
    (hm' : R.AdjointWeight M ν) (hn : μ ≠ 0) (hy : M ≠ 0) :
    ∃ k : ℕ, chain A M k ≠ 0 ∧ chain A M (k+1) = 0 := by
  by_cases he : adM A M = 0
  · exact ⟨0,hy,he⟩
  obtain ⟨k,_,hk,hz⟩ := chain_last hV ha hm ha' hm' hn he
  exact ⟨k,hk,hz⟩

lemma string_before {k l : ℕ} (h : chain A M l ≠ 0) (hle : k ≤ l) :
    chain A M k ≠ 0 := by
  intro hz
  apply h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hle
  clear h hle
  induction r with
  | zero => exact hz
  | succ r ih => rw [← add_assoc,chain_step,ih,map_zero]

lemma reflect_positive (hV : V.cT ≠ 0)
    (ha : A ∈ lieImage V) (hm : M ∈ lieImage V) (ha' : R.AdjointWeight A μ)
    (hm' : R.AdjointWeight M ν) (hb : adM A Aᴴ = R.linearH μ)
    (hp : 0 < μ ⬝ᵥ μ) (hy : M ≠ 0) (hj : 0 < μ ⬝ᵥ ν) :
    ∃ n : ℕ, 0 < n ∧ 2 * (μ ⬝ᵥ ν) = (n:ℝ) * (μ ⬝ᵥ μ) ∧
      R.rootOrZero (ν - (n:ℝ) • μ) := by
  have hn : μ ≠ 0 := by rintro rfl; rw [zero_dotProduct] at hp; exact hp.false
  obtain ⟨k,hk,hz⟩ := string_last hV ha hm ha' hm' hn hy
  have h₁ := adjoint_weight ha'
  have h₂ := chain_weight ha' hm' k
  have h₃ : adM Aᴴ Aᴴᴴ = R.linearH (-μ) := by
    rw [conjTranspose_conjTranspose,ad_skew,hb,← neg_one_smul ℝ μ,R.linearH_scale,
      Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
  rw [chain_step] at hz
  have h₄ : adM Aᴴᴴ (chain A M k) = 0 := by rwa [conjTranspose_conjTranspose]
  obtain ⟨l,hl,hs⟩ := string_last hV (lieImage_star ha) (chain_mem ha hm k)
    h₁ h₂ (neg_ne_zero.mpr hn) hk
  have ht := chain_lower h₁ h₂ h₃ h₄ l
  rw [hs,map_zero] at ht
  have ht' := Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp ht.symm).resolve_right hl)
  have he := (mul_eq_zero.mp (neg_eq_zero.mp ht')).resolve_left (by positivity)
  rw [neg_dotProduct,neg_dotProduct,dotProduct_neg,dotProduct_add,
    dotProduct_smul,smul_eq_mul] at he
  have hk' : 2*k < l := by
    by_contra! h
    have h' : 2*(k:ℝ) ≥ (l:ℝ) := by exact_mod_cast h
    nlinarith
  obtain ⟨n,hn'⟩ := Nat.exists_eq_add_of_le hk'.le
  have he' : (l:ℝ) = 2 * (k:ℝ) + n := by exact_mod_cast hn'
  refine ⟨n,by omega,by nlinarith,?_⟩
  have hm₁ := (chain_weight h₁ h₂ (k+n)).mem hV (chain_mem (lieImage_star ha)
    (chain_mem ha hm k) _) (string_before hl (by omega))
  rw [Nat.cast_add,smul_neg,add_smul,← sub_eq_add_neg,add_comm ν,add_sub_add_left_eq_sub] at hm₁
  exact hm₁

theorem reflect_root (fr : RootFrame R ρ) (a b : J) :
    ∃ n : ℤ, 2 * (R.rootWeight a ⬝ᵥ R.rootWeight b) =
      (n:ℝ) * (R.rootWeight a ⬝ᵥ R.rootWeight a) ∧
      R.rootOrZero (R.rootWeight b - (n:ℝ) • R.rootWeight a) := by
  have : Nonempty J := ⟨a⟩
  have hp : 0 < R.rootWeight a ⬝ᵥ R.rootWeight a := R.root_length a
  rcases lt_trichotomy 0 (R.rootWeight a ⬝ᵥ R.rootWeight b) with h|h|h
  · obtain ⟨n,_,he,hw⟩ := reflect_positive fr.positive.ne' (R.root a) (R.root b)
      (R.adjoint_raise a) (R.adjoint_raise b) (fr.coroot a) hp (fr.faithful b) h
    exact ⟨n,by simpa using he,by simpa using hw⟩
  · exact ⟨0,by rw [← h]; simp,by simpa using (show R.rootOrZero (R.rootWeight b)
      from Or.inr (Or.inl ⟨b,rfl⟩))⟩
  have hb : adM (R.F a) (R.F a)ᴴ = R.linearH (-R.rootWeight a) := by
    rw [show (R.F a)ᴴ = R.E a from conjTranspose_conjTranspose _,ad_skew,fr.coroot,
      ← neg_one_smul ℝ (R.rootWeight a),R.linearH_scale,
      Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul]
  obtain ⟨n,_,he,hw⟩ := reflect_positive fr.positive.ne' (lieImage_star (R.root a)) (R.root b)
    (R.adjoint_lower a) (R.adjoint_raise b) hb
    (by rwa [neg_dotProduct,dotProduct_neg,neg_neg]) (fr.faithful b)
    (by rwa [neg_dotProduct,neg_pos])
  rw [neg_dotProduct,neg_dotProduct,dotProduct_neg,neg_neg] at he
  refine ⟨-(n:ℤ),by push_cast; linarith,?_⟩
  simpa only [Int.cast_neg,Int.cast_natCast,neg_smul,smul_neg] using hw

lemma reflected_square {u w : I → ℝ} {t : ℝ}
    (ht : 2 * (u ⬝ᵥ w) = t * (u ⬝ᵥ u)) :
    (w - t • u) ⬝ᵥ (w - t • u) = w ⬝ᵥ w := by
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm w u]
  linear_combination -t * ht

end Kpz.Yangian.SimpleRoots

