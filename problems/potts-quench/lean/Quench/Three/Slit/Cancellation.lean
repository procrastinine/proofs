module

public import Quench.Three.Slit.Gauge

/-!
# Cancellations of the twisted spin sums at intact bonds

The vertical identity compares two weights before moving the cut.
For the horizontal identity the upper two spin functions are first
read after the change of variables on a ray. The source shift includes
its displacement if the origin belongs to that ray.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Slit.Chart

variable {V : Type*} {G : FK.Grid V} {n i j : ℤ} (S : Chart G n)

theorem factor {L : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ L)
    {f g : ℤ × ℤ → ℝ} {c d : ℝ}
    (hf : f p = c) (hg : g p = d) (h : ∀ q ∈ L, q ≠ p → f q = g q) :
    ∃ K, (∏ q ∈ L, f q) = c * K ∧ (∏ q ∈ L, g q) = d * K := by
  have he : (∏ q ∈ L.erase p, f q) = ∏ q ∈ L.erase p, g q :=
    prod_congr rfl fun q hq => h q (mem_erase.mp hq).2 (mem_erase.mp hq).1
  refine ⟨_,?_,(mul_prod_erase L g hp).symm.trans (by rw [hg])⟩
  rw [← mul_prod_erase L f hp,hf,he]

def read (s : V → Colour) (k : Colour) (i j : ℤ) :=
  S.colour s i j - S.colour s 0 0 - k

theorem vertical_weights (s : V → Colour) (h : (i,j) ∈ verticalSites n) (k : Colour) :
    ∃ K : ℝ, S.seam (i-1) j s = W (S.read s k i (j+1) - S.read s k i j - 1) * K ∧
      S.seam i j s = W (S.read s k i (j+1) - S.read s k i j) * K := by
  have he (p : ℤ × ℤ) : S.verticalFactor (i-1) j s p =
      W (S.U s p - ray i j p.1 p.2 - if p = (i,j) then 1 else 0) := by
    rcases p with ⟨v,w⟩
    rw [verticalFactor, ← ray_start]
    congr 1
    dsimp
    abel
  have hc : S.U s (i,j) = S.read s k i (j+1) - S.read s k i j := by
    simp only [U,read]
    abel
  obtain ⟨K,h₁,h₂⟩ := factor h (f := S.verticalFactor (i-1) j s)
    (g := S.verticalFactor i j s) rfl rfl
    (fun p _ hp => by rw [he]; simp [hp,verticalFactor])
  refine ⟨(∏ p ∈ horizontalSites n, S.H s p) * K,?_,?_⟩
  · rw [seam,h₁,he,hc]
    simp [ray,mul_left_comm]
  rw [seam,h₂,verticalFactor,hc]
  simp [ray,mul_left_comm]

def shifted (i j : ℤ) := offset (j-1) + ray i j 0 0

theorem horizontal_weights (s : V → Colour) (h : (i,j) ∈ horizontalSites n) (k : Colour) :
    ∃ K : ℝ, S.seam i j (S.lowerRay i j s) =
        W (S.read s k (i+1) j - S.read s k i j - 1) * K ∧
      S.seam i (j-1) s = W (S.read s k (i+1) j - S.read s k i j) * K := by
  have hc : S.colour s (i+1) j - S.colour s i j = S.read s k (i+1) j - S.read s k i j := by
    unfold read
    abel
  obtain ⟨K,h₁,h₂⟩ := factor h (f := S.H (S.lowerRay i j s)) (g := S.H s) rfl rfl
    (fun p hp hne => by rw [S.lower_H i j s hp]; simp [hne,H])
  refine ⟨K * ∏ p ∈ verticalSites n, S.verticalFactor i (j-1) s p,?_,?_⟩
  · rw [seam,h₁,S.lower_vertical,S.lower_H i j s h]
    simp only [ite_true,hc,mul_assoc]
  rw [seam,h₂]
  simp only [H,hc,mul_assoc]

theorem horizontal_reads (s : V → Colour) (h : (i,j) ∈ horizontalSites n) :
    S.read (S.lowerRay i j s) (shifted i j) i j = S.read s (offset (j-1)) i j ∧
    S.read (S.lowerRay i j s) (shifted i j) (i+1) j =
      S.read s (offset (j-1)) (i+1) j - 1 := by
  obtain ⟨hi,hj⟩ := horizontal_mem.mp h
  have h₀ : ray i j i j = 0 := by simp [ray]
  have h₁ : ray i j (i+1) j = 1 := by simp [ray]
  simp only [read, S.lower_colour i j s S.origin S.origin,
    S.lower_colour i j s (J_start hi) hj, S.lower_colour i j s (J_end hi) hj, shifted,h₀,h₁]
  constructor <;> abel

variable [Fintype V] [DecidableEq V]

def observation (i j : ℤ) (k : Colour) (f : Colour → ℝ) (v w : ℤ) :=
  (∑ s, S.seam i j s * f (S.read s k v w)) / (G.model Colour).Z ⊥ S.edges

theorem vertical_cancel (h : (i,j) ∈ verticalSites n) (k : Colour) :
    S.observation (i-1) j k B i j + S.observation (i-1) j k D i (j+1) +
      (S.observation i j k A i j + S.observation i j k C i (j+1)) = 0 := by
  unfold observation
  rw [← add_div, ← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero ?_))
  intro s _
  obtain ⟨K,h₁,h₂⟩ := S.vertical_weights s h k
  rw [h₁,h₂]
  linear_combination K * vertical (S.read s k i j) (S.read s k i (j+1))

theorem horizontal_cancel (h : (i,j) ∈ horizontalSites n) :
    S.observation i j (shifted i j) A i j + S.observation i j (shifted i j) B (i+1) j +
      (S.observation i (j-1) (offset (j-1)) C i j +
        S.observation i (j-1) (offset (j-1)) D (i+1) j) = 0 := by
  unfold observation
  rw [← add_div, ← add_div, ← add_div]
  conv_lhs =>
    lhs
    lhs
    rw [← sum_add_distrib, ← Equiv.sum_comp (S.lowerRay i j)]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero ?_))
  intro s _
  obtain ⟨K,h₁,h₂⟩ := S.horizontal_weights s h (offset (j-1))
  obtain ⟨hu,hv⟩ := S.horizontal_reads s h
  rw [h₁,h₂,hu,hv]
  linear_combination K * horizontal
    (S.read s (offset (j-1)) i j) (S.read s (offset (j-1)) (i+1) j)

end Quench.Potts.Three.Slit.Chart
