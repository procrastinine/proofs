import Kpz.ThermalCurrent.VertexReachWords

/-!
# Triangular conservation laws

A local intertwining relation may change the formula of a conserved
charge across a site. It suffices that its leading register term is
unchanged and that the correction contains only terms of lower
degree. The same statement then holds for every word in the charges.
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

def degree (g : ι → ℕ) (w : List ι) : ℕ := (w.map g).sum

def lower (A : ι → Mat α) (g : ι → ℕ) (d n : ℕ) : Submodule ℂ (PairM α (Fin d)) :=
  Submodule.span ℂ {Z | ∃ w : List ι, degree g w < n ∧ ∃ B : Mat (Fin d), Z = product A w ⊗ₖ B}

lemma lower_mem (A : ι → Mat α) {w : List ι} (hw : degree g w < n) (B : Mat (Fin d)) :
    product A w ⊗ₖ B ∈ lower A g d n := Submodule.subset_span ⟨w,hw,B,rfl⟩

lemma lower_mul {X Y : PairM α (Fin d)} {k : ℕ}
    (hx : X ∈ lower A g d n) (hy : Y ∈ lower A g d m)
    (hk : n+m ≤ k+1) : X*Y ∈ lower A g d k := by
  unfold lower at hx hy
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem X Y hx hy =>
    obtain ⟨w,hw,B,rfl⟩ := hx
    obtain ⟨v,hv,E,rfl⟩ := hy
    rw [← mul_kronecker_mul,← append]
    apply lower_mem
    rw [show degree g (w++v) = degree g w + degree g v by
      simp only [degree,List.map_append,List.sum_append]]
    omega
  | zero_left => rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right => rw [mul_zero]; exact Submodule.zero_mem _
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul_left _ _ _ _ _ h₁ => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h₁
  | smul_right _ _ _ _ _ h₁ => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h₁

theorem leading {M : ι → PairM α (Fin d)}
    (hm : ∀ i, M i - A i ⊗ₖ 1 ∈ lower A g d (g i)) (w : List ι) :
    product M w - product A w ⊗ₖ 1 ∈ lower A g d (degree g w) := by
  induction w with
  | nil => simp [product]
  | cons i w ih =>
    let W := product A w ⊗ₖ (1:Mat (Fin d))
    let B := A i ⊗ₖ (1:Mat (Fin d))
    have ha : B ∈ lower A g d (g i + 1) := by
      simpa only [product,List.map_singleton,List.prod_singleton] using
        lower_mem A (g := g) (n := g i+1) (w := [i]) (by simp [degree]) (1 : Mat (Fin d))
    have hv : W ∈ lower A g d (degree g w + 1) :=
      lower_mem A (Nat.lt_succ_self _) 1
    have hk : degree g (i::w) = g i + degree g w := rfl
    have h₁ := lower_mul (hm i) ih (k := degree g (i::w)) (by omega)
    have h₂ := lower_mul (hm i) hv (k := degree g (i::w)) (by omega)
    have h₃ := lower_mul ha ih (k := degree g (i::w)) (by omega)
    have hw : product A (i::w) ⊗ₖ (1:Mat (Fin d)) = B * W := by
      dsimp only [B,W]; rw [← mul_kronecker_mul,one_mul]; rfl
    rw [hw,show product M (i::w) = M i * product M w from rfl,
      show M i * product M w - B * W =
        (M i - B) * (product M w - W) + (M i - B) * W + B * (product M w - W) by
        noncomm_ring]
    exact Submodule.add_mem _ (Submodule.add_mem _ h₁ h₂) h₃

structure Triangular (R : Gate α d) (A : ι → Mat α) (g : ι → ℕ)
    (U V : ι → PairM α (Fin d)) : Prop where
  relations : ∀ i, R.R * U i = V i * R.R
  input : ∀ i, U i - A i ⊗ₖ 1 ∈ lower A g d (g i)
  output : ∀ i, V i - A i ⊗ₖ 1 ∈ lower A g d (g i)

theorem Triangular.word {U V : ι → PairM α (Fin d)} (h : Triangular R A g U V)
    (w : List ι) : R.R * product U w = product V w * R.R := by
  induction w with
  | nil => simp [product]
  | cons i w ih =>
    change R.R * (U i * product U w) = (V i * product V w) * R.R
    rw [← Matrix.mul_assoc,h.relations,Matrix.mul_assoc,ih,← Matrix.mul_assoc]

end Reach
end Kpz.ThermalCurrent
