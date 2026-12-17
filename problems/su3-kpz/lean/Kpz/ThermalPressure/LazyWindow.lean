import Kpz.ThermalPressure.LazyBudget

/-!
# Uniform windows from the physical kernels and cut vectors
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Joint Joint.RowFamily Real Kpz.Profile Kpz.Profile.Cut
open Scatter.Cell RowSum Jet.Strip
open Kpz.ThermalState.Fusion

variable {b : ℕ} {e : G.form.H} {F : RowFamily G.equilibrium e b}
  {Y : RowIndex b → ℂ → G.form.H} {L M U C r : ℝ}


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {ρ : C(X,ℂ) →⋆ₐ[ℂ] (G.form.H →L[ℂ] G.form.H)}

theorem LeftRows.up (g : LeftRows G F Y C) {D : ℝ} (hd : C ≤ D) : LeftRows G F Y D := by
  have hc := g.large
  have step (i : RowIndex b) (x : ℝ) :
      C*(width i+|x|) ≤ D*(width i+|x|) :=
    mul_le_mul_of_nonneg_right hd (zero_le_one.trans (scale_large i x))
  have price' (i : RowIndex b) (x : ℝ) :
      allowance C (width i+|x|) ≤ allowance D (width i+|x|) :=
    mul_le_mul_of_nonneg_right hd (by linarith [Real.log_nonneg (scale_large i x)])
  refine ⟨hc.trans hd,fun i x => (g.single i x).enlarge hc (scale_large _ _) (step _ _),
    fun i x => (g.size i x).trans (mul_le_mul_of_nonneg_right hd (by unfold width; positivity)),
    fun i x => (g.adjacent i x).trans (price' _ _),?_,?_⟩
  · intro i x h hp hh
    exact (g.difference i x _ hp hh).trans (mul_le_mul_of_nonneg_left (price' _ _) hp.le)
  intro i x t ht
  obtain ⟨v,hv,hw,hs⟩ := g.paired i x t ht
  exact ⟨v,hv,hw.enlarge hc (scale_large _ _) (step _ _),hs.trans (price' _ _)⟩

lemma enough_resolution {B K δ σ : ℝ} (hk : 1 ≤ K) (hd : 0 < δ)
    (hL : 1 ≤ L) (he : B ≤ δ*σ^2*L) :
    (2/L)*B ≤ Joint.rate δ σ K ^2 := by
  rw [rate_square _ _ hd,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < L)]
  have h₁ : 2 ≤ 256*K^2 := by nlinarith
  linarith only [he,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ δ*σ^2*L by
    have hl := zero_le_one.trans hL
    positivity)]

/-- Over every event in an arbitrary arc, a single choice of logarithmic
factor controls the increments. The same cutoff also supplies the energy
tail bound needed in the reconstruction of the frequencies. -/
theorem LeftRows.window (g : LeftRows G F Y C)
    (A : Model G.equilibrium F.operators ρ) (D : Transform ρ e)
    (he : ‖e‖ = 1) (hc : e ∈ G.equilibrium.core) (hY : F.Paired Y) :
    ∃ J Z : ℝ, 1 ≤ J ∧ 0 ≤ Z ∧ ∃ p : ℕ, ∀ {s : Set X} {k δ σ T M r L : ℝ},
    Arc A s k δ σ → 1 ≤ M → 1/2 ≤ T → T < 1 → 1 ≤ r →
    1 ≤ σ^2*r^2 → 1 ≤ δ*σ^2*r^3 →
    let B := Continuation.apertureCost Z p (3*M) T
    let P := B + 32*δ*waveMass G.equilibrium e
    256*J*r ≤ L → P ≤ δ*L → P ≤ δ*σ^2*L →
    let a := Joint.rate δ σ (budget (4*J) L)
    (Window ((cyclicLaw ρ e).restrict s) (fun i => (extend A D i).F)
       M r a T B) ∧ (2/L)*B ≤ a^2 := by
  let J := max C (1+2*waveMass G.equilibrium e)
  have hu : C ≤ J := le_max_left _ _
  have hj : 1+2*waveMass G.equilibrium e ≤ J := le_max_right _ _
  have j₀ := g.large.trans hu
  obtain ⟨Z,hz,p,hp⟩ := RowFamily.window A D he hc hY
  refine ⟨J,Z,j₀,hz,p,?_⟩
  intro s k δ σ T M r L I hm ht ht' hr hs hw B P hl h₀ h₁ a
  have hL : 1 ≤ L := by nlinarith only [j₀,hr,hl]
  have hB : 1 ≤ B := by
    have h₀ : 0 < 1-T := by linarith
    have hm' := zero_le_one.trans hm
    unfold B Continuation.apertureCost
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨hc₀,hk⟩ := budget_ready hj hL I.pos I.small hB h₀ h₁
  exact ⟨hp I hm ht ht' hr hs hw hc₀ hk ((g.up hu).increments hL hl M),
    enough_resolution hc₀.large I.pos hL ((le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num) I.pos.le) (waveMass_nonneg _ _))).trans h₁)⟩

end HalfLine

end Kpz.ThermalPressure

