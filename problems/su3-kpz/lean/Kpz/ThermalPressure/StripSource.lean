import Kpz.ThermalPressure.SourceExtend

/-!
# Poisson extension for a rectangular physical site
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Finset

lemma strip_atoms {X : Atoms} (h : Supported X 1) (x : ℝ) :
    (read x X).re =
      Jet.extend (fun u => (read (u+Complex.I*(1/2:ℝ)) X +
        read (u-Complex.I*(1/2:ℝ)) X).re) x + (X 1).re * (2*π*Jet.strip x) := by
  have hk (k : ℤ) (h₀ : k ∈ X.support) : 1 ≤ k :=
    le_of_not_gt fun hl => Finsupp.mem_support_iff.mp h₀ (h _ hl)
  have hs : ∀ u : ℝ, read (u+Complex.I*(1/2:ℝ)) X + read (u-Complex.I*(1/2:ℝ)) X =
      ∑ k ∈ X.support, X k * edgePair k (1/2) u := by
    intro u
    rw [read_apply,read_apply,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [edgePair,read_atom,read_atom,mul_add]
  rw [read_apply,Complex.re_sum,Jet.extend]
  simp only [hs,Complex.re_sum,mul_sum]
  rw [integral_finsetSum X.support (fun k hk' => (strip_atom x (X k) (hk k hk')).1)]
  have ht := sum_congr (s₁:=X.support) rfl fun k h₀ => (strip_atom x (X k) (hk k h₀)).2
  rw [ht,sum_add_distrib,sum_ite_eq']
  split
  · rfl
  next hn => rw [Finsupp.notMem_support_iff.mp hn,Complex.zero_re,zero_mul]

variable {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}

lemma source_extension (h : SourceModel site atoms edge) (i : RowIndex d) (x : ℝ) :
    let F := siteSource site atoms edge
    realPart F i x = Jet.extend (realPart (hor (F-priorWeight*F)+ver (priorWeight*F)) i) x +
      if i = site then 2*π*Jet.strip x else 0 := by
  rcases i with ⟨a,n⟩
  dsimp only
  have ht := strip_atoms (h.data.supports n a) x
  have he (u : ℝ) : read (u+Complex.I*(1/2:ℝ)) (siteLayers site atoms n a) +
      read (u-Complex.I*(1/2:ℝ)) (siteLayers site atoms n a) =
      inward (siteLayers site atoms) n a u := h.data.boundary h.fusion n a u
  have hk : a.val + 1 = site.1.val + 1 ∧ n+1=site.2+1 ↔ (a,n) = site := by
    simp [Prod.ext_iff,Fin.ext_iff]
  simp only [he,h.data.first,hk,apply_ite Complex.re,Complex.one_re,Complex.zero_re,ite_mul,one_mul,
    zero_mul] at ht
  unfold Kpz.ThermalState.Fusion.realPart
  simp only [source_inward,siteSource_eq]
  exact ht

end Kpz.ThermalPressure
