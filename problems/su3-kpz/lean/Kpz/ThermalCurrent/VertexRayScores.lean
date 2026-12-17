import Kpz.ThermalCurrent.VertexRayMetric

/-!
# Dominance and the exceptional Casimir spectra

Every possible nonzero shift is an actual shortest root. The table
excludes all but the permitted shifts by pairing with a positive
root. Its score is the quadratic Casimir evaluated from the half sum
of the same positive system.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

open Branching
open scoped ComplexOrder

namespace ShortRoot

variable {η ξ μ : L → ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ} {z w : Matrix Unit (Fin d) ℂ}


variable {E F : One d} {u : L → ℝ} {i j k p : J} {y : Matrix (Fin d) Unit ℂ}


variable {r m' : ℕ}

namespace Data

variable {D : Data r m'} {e : Fin r ≃ J} (P : D.Path) (h : D.Realized U e)
    (H : RootFrame U ρ)

lemma vector_sign (i : Fin r) (s : Bool) :
    vector U e (signed i s) = if s then U.rootWeight (e i) else -U.rootWeight (e i) := by
  cases s <;> simp [vector,signed]

include h H

lemma Realized.score (a : Label r) :
    (D.scale:ℝ) * rootCasimir ρ (D.jointWeight U e a) = D.score a := by
  have h₁ :
      (D.scale:ℝ) * (D.jointWeight U e a ⬝ᵥ D.jointWeight U e a) =
        (D.inner D.site D.site + D.inner a a + 2 * D.inner D.site a : ℤ) := by
    push_cast
    rw [← h.inner,← h.inner,← h.inner,vector_site,jointWeight,
      add_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_comm (vector U e a) (D.root U e)]
    ring
  rw [rootCasimir,mul_add,h₁]
  conv_rhs => rw [Data.score,Int.cast_add,Int.cast_sum]
  congr 1
  simp_rw [← h.pair a]
  rw [← Finset.mul_sum,← sum_dotProduct,Equiv.sum_comp e U.rootWeight,
    H.half,smul_dotProduct,smul_eq_mul]

include P

lemma Realized.positive_label (hx : U.HighestColumn (D.root U e) x)
    (hw : U.HasWeight X η) (hn : X ≠ 0) (i : Fin r) (s : Bool)
    (he : η = vector U e (signed i s))
    (hd : ∀ j, 0 ≤ U.rootWeight j ⬝ᵥ (D.root U e + η)) :
    ∃ t, η = vector U e (D.label t) := by
  have : Nonempty J := ⟨e i⟩
  have hb := StringWeight.radius H hx hw hn
  have ht : (D.gram i i : ℝ) ≤ D.gram D.highest D.highest := by
    rw [← h,← h]
    refine mul_le_mul_of_nonneg_left ?_ (positive P).le
    rw [he,vector_sign] at hb
    cases s <;> simpa only [Bool.false_eq_true,ite_false,ite_true,neg_dotProduct,
      dotProduct_neg,neg_neg,root] using hb
  have hg := le_antisymm (show D.gram i i ≤ D.gram D.highest D.highest by exact_mod_cast ht)
    (P.least i)
  rcases P.dominant i s hg with ⟨t,h₀⟩|⟨j,h₀⟩
  · exact ⟨t,h₀.symm ▸ he⟩
  have hc : 0 ≤ (D.scale:ℝ) * (U.rootWeight (e j) ⬝ᵥ D.jointWeight U e (signed i s)) :=
    mul_nonneg (positive P).le (by rw [jointWeight,← he]; exact hd _)
  rw [h.pair] at hc
  exact (h₀.not_ge (by exact_mod_cast hc)).elim

lemma Realized.candidate (hx : U.HighestColumn (D.root U e) x)
    (hw : U.HasWeight X η) (hn : X ≠ 0)
    (hd : ∀ j, 0 ≤ U.rootWeight j ⬝ᵥ (D.root U e + η)) :
    ∃ t, η = vector U e (D.label t) := by
  rcases ShortRoot.support H hx (h.shortest P) hw hn with hz|⟨j,hj⟩|⟨j,hj⟩
  · obtain ⟨t,ht⟩ := P.zero
    exact ⟨t,by simp [hz,ht,vector]⟩
  · obtain ⟨i,rfl⟩ := e.surjective j
    exact h.positive_label P H hx hw hn i true (by simpa only [vector_sign,ite_true] using hj) hd
  obtain ⟨i,rfl⟩ := e.surjective j
  exact h.positive_label P H hx hw hn i false (by simpa [vector_sign] using hj) hd

variable {F : Type} [Fintype F] {T : TensorSquare V F} {wt : F → L → ℝ}
    (C : T.pair.HighestSectors U U.H U.E wt)

include C in
theorem Realized.labels (hx : U.HighestColumn (D.root U e) x) :
    ∃ f : F ↪ Fin m', ∀ j, wt j = D.jointWeight U e (D.label (f j)) := by
  have : Nonempty J := ⟨e D.highest⟩
  have hi := PowerPair.distinct H hx C (ShortRoot.simple H hx (h.shortest P) (h.generates P))
  have h₁ (j : F) : ∃ t, wt j = D.jointWeight U e (D.label t) := by
    obtain ⟨z,hz,hn⟩ := Branching.nonzero (PowerPair.levi H hx C j)
    have hv := SiteRay.square_column H.positive.ne' (SiteRay.self_column H.positive.ne' hz hn)
    have hd (k : J) : 0 ≤ U.rootWeight k ⬝ᵥ wt j := by
      obtain ⟨Y,hy,hj,he⟩ := C.source j
      exact RootBasis.dominant_pairing H.positive hy he (C.weight j Y hj he) (H.faithful k)
    obtain ⟨t,ht⟩ := h.candidate P H hx hv.weight hv.ne
      (fun k => by rw [add_sub_cancel]; exact hd k)
    exact ⟨t,by rw [jointWeight,← ht,add_sub_cancel]⟩
  choose f hf using h₁
  exact ⟨⟨f,fun i j he => hi (by rw [hf,hf,he])⟩,hf⟩

end Data
end ShortRoot
end Kpz.ThermalCurrent
