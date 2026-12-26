import Kpz.WeakField.Directions
import Kpz.ThermalCells.SiteLimit

/-!
# Weak-field bounds in microscopic units

For any choice of sufficiently long cells, the spin correlation is
the limit of the same periodic connected pairs. The limiting atom
can be read from the growth of the second moment and is therefore
independent of the cell size as well.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

open Kpz.Yangian.Cells

variable {N d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open Kpz.ThermalTransport Kpz.Singlet
variable (μ : ℝ) (hv : V.act v ≠ 0)

open Equilibrium.Offset
open scoped InnerProductSpace

theorem microscopic_limit (t : ℝ) (x : ℤ) :
    Tendsto (fun L => (Q.siteFieldRing c (V.act v) (V.act v) (V.act v) β μ t x (m*L)).re)
      atTop (𝓝 ((physical Q hc v β μ hv).correlation.C t x)) := by
  let g := state Q hc v β μ
  have h (i : Fin m) := (Complex.continuous_re.tendsto _).comp
    (Q.site_field_limit hc β (V.act v) μ g rfl (V.act_herm v) (V.act_herm v) t x i)
  have ht := (tendsto_finsetSum Finset.univ fun i _ => h i).div_const (m:ℝ)
  simp only [Function.comp_def,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (show (m:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne m))] at ht
  rw [physical,GibbsLimit.componentCharge,Equilibrium.Balance.correlation]
  exact ht

theorem independent (hc' : width c + 1 ≤ n) :
    (physical Q hc v β μ hv).correlation = (physical Q hc' v β μ hv).correlation := by
  let f (t : ℝ) (x : ℤ) (L : ℕ) := (Q.siteFieldRing c (V.act v) (V.act v) (V.act v) β μ t x L).re
  have he : (physical Q hc v β μ hv).correlation.C = (physical Q hc' v β μ hv).correlation.C := by
    funext t x
    exact tendsto_nhds_unique
      (factorial_subsequence (f:=f t x) (microscopic_limit Q hc v β μ hv t x))
      (factorial_subsequence (f:=f t x) (microscopic_limit Q hc' v β μ hv t x))
  generalize (physical Q hc v β μ hv).correlation = A at *
  generalize (physical Q hc' v β μ hv).correlation = B at *
  cases A
  cases B
  simpa using he

theorem ballistic :
    Tendsto (fun t => (physical Q hc v β μ hv).correlation.moment 2 t/t^2)
      atTop (𝓝 (((physical Q hc v β μ hv).spectrum.symm.I 0).real {0})) := by
  let A := physical Q hc v β μ hv
  refine (Kpz.Transport.ballistic_limit _).congr fun t => ?_
  rw [A.correlation.second_current A.transform A.weak_symm_current]

theorem atom_independent (hc' : width c + 1 ≤ n) :
    ((physical Q hc v β μ hv).spectrum.symm.I 0).real {0} =
      ((physical Q hc' v β μ hv).spectrum.symm.I 0).real {0} := by
  have h := ballistic Q hc v β μ hv
  rw [independent Q hc v β μ hv hc'] at h
  exact tendsto_nhds_unique h (ballistic Q hc' v β μ hv)



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E →ₗ[ℝ] Flows)

/-- The two universal lower estimates in the joint crossover theorem.
The constants work for every unit spin direction and every sufficiently
long choice of cell in a fixed compact family of nonzero flows. -/
theorem weaklower (hV : 0 < V.cT) {S : Set (E × ℝ)}
    (hs : IsCompact S) (hne : ∀ z ∈ S, F z.1 ≠ 0) :
    ∃ δ k T : ℝ, 0 < δ ∧ 0 < k ∧ 0 < T ∧
      ∀ z ∈ S, ∀ v (hv : v ∈ directions N), ∀ μ : ℝ, |μ| ≤ δ →
      ∀ {m : ℕ} [NeZero m] (hc : width (F z.1) + 1 ≤ m),
        let A := physical Q hc v z.2 μ (nonzero v hV hv)
        (∀ t x, Tendsto (fun L => (Q.siteFieldRing (F z.1) (V.act v) (V.act v) (V.act v)
          z.2 μ t x (m*L)).re) atTop (𝓝 (A.correlation.C t x))) ∧
        k*μ^2 ≤ (A.spectrum.symm.I 0).real {0} ∧
        ∀ t : ℝ, T ≤ t → k*(t+μ^2*t^2) ≤ A.correlation.moment 2 t := by
  obtain ⟨l,_,_,hw⟩ := finite_width F 0
  have hw' (z : E) : width (F z) + 1 ≤ l+1 := Nat.succ_le_succ (hw z)
  obtain ⟨δ,k,T,hδ,hk,hT,h⟩ := all_directions Q F hw' hV hs hne
  refine ⟨δ,k,T,hδ,hk,hT,?_⟩
  intro z hz v hv μ hμ m _ hc
  have he := h z hz v hv μ hμ
  refine ⟨microscopic_limit Q hc v z.2 μ (nonzero v hV hv),?_⟩
  dsimp only at he ⊢
  rw [atom_independent Q hc v z.2 μ _ (hw' z.1),independent Q hc v z.2 μ _ (hw' z.1)]
  exact he


end Kpz.WeakField
