import Kpz.ThermalCurrent.VertexPowerSite

/-!
# Growth along a ray of dominant weights

The Casimir fixes the two variance constants, while the Weyl
product bounds the auxiliary dimension. The factors of this
product need no uniform estimate beyond their explicit slopes.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Kpz.ThermalRegister Kpz.ThermalVertex

variable {L I J : Type} [Fintype L] [Fintype I] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {P : PairSpectrum A V J} {root : J}

theorem rootCasimir_scale (ρ ω : L → ℝ) (s : ℝ) :
    rootCasimir ρ (s • ω) = (ω ⬝ᵥ ω)*s^2 + 2*(ρ ⬝ᵥ ω)*s := by
  simp only [rootCasimir,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

structure DominantRay (ω ρ : L → ℝ) : Prop where
  nonzero : 0 < ω ⬝ᵥ ω
  positive : 0 ≤ ρ ⬝ᵥ ω

namespace DominantRay

def lo (N : ℕ) (ω : L → ℝ) : ℝ := (ω ⬝ᵥ ω) / N

def hi (N : ℕ) (ω ρ : L → ℝ) : ℝ := rootCasimir ρ ω / N

variable (h : DominantRay ω ρ)
include h

theorem scales (hs : 1 ≤ s) :
    (ω ⬝ᵥ ω) * (s:ℝ)^2 ≤ rootCasimir ρ ((s:ℝ) • ω) ∧
    rootCasimir ρ ((s:ℝ) • ω) ≤ rootCasimir ρ ω * (s:ℝ)^2 := by
  have hr := h.positive
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  rw [rootCasimir_scale,rootCasimir,add_mul]
  exact ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hs' (by decide)) (by positivity))⟩

theorem growth (hs : 1 ≤ s)
    (hc : (N:ℝ) * A.cT = rootCasimir ρ ((s:ℝ) • ω)) :
    0 < lo N ω ∧ lo N ω * s^2 ≤ A.cT ∧ A.cT ≤ hi N ω ρ * s^2 := by
  obtain ⟨hl,hu⟩ := h.scales hs
  have ht := h.nonzero
  have he : (0:ℝ) < N := by
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg N)
    have hp : 0 < (ω ⬝ᵥ ω) * (s:ℝ)^2 := by positivity
    rw [← hc,hz,zero_mul] at hl
    exact hp.not_ge hl
  rw [lo,hi,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ he,le_div_iff₀ he,
    mul_comm A.cT,hc]
  exact ⟨div_pos ht he,hl,hu⟩

theorem family {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
    {A : ∀ s, Rep G (ι s)}
    (hc : ∀ᶠ s : ℕ in atTop, (N:ℝ) * (A s).cT = rootCasimir ρ ((s:ℝ) • ω)) :
    0 < lo N ω ∧ ∀ᶠ s : ℕ in atTop, lo N ω * s^2 ≤ (A s).cT ∧
      (A s).cT ≤ hi N ω ρ * s^2 := by
  obtain ⟨s,hs,hc'⟩ := ((eventually_ge_atTop 1).and hc).exists
  refine ⟨(h.growth hs hc').1,?_⟩
  filter_upwards [eventually_ge_atTop 1,hc] with t ht he
  exact (h.growth ht he).2

end DominantRay

/-- The Weyl dimension formula written in root coordinates. -/
def WeylProduct (s : ℕ) (M : ℕ) (ω ρ : L → ℝ) (roots : I → L → ℝ) : Prop :=
  (M:ℝ) = ∏ i, (((s:ℝ) • ω + ρ) ⬝ᵥ roots i) / (ρ ⬝ᵥ roots i)

theorem weyl_dimension {D : ℕ → ℕ} {roots : I → L → ℝ}
    (hp : ∀ i, 0 < ρ ⬝ᵥ roots i) (hq : ∀ i, 0 ≤ ω ⬝ᵥ roots i)
    (hw : ∀ᶠ s in atTop, WeylProduct s (D s) ω ρ roots) :
    ∀ᶠ s : ℕ in atTop, D s ≤ (s+1)^(2 * Fintype.card I) := by
  have hm : ∀ᶠ s : ℕ in atTop, ∀ i, (ω ⬝ᵥ roots i) / (ρ ⬝ᵥ roots i) ≤ s :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop _)
  filter_upwards [hm,hw] with s h he
  have hu (i : I) : (((s:ℝ) • ω + ρ) ⬝ᵥ roots i) / (ρ ⬝ᵥ roots i) ≤
      ((s:ℝ)+1)^2 := by
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,add_div,div_self (hp i).ne',mul_div_assoc]
    nlinarith only [mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg s),Nat.cast_nonneg s (α:=ℝ)]
  have hn (i : I) : 0 ≤ (((s:ℝ) • ω + ρ) ⬝ᵥ roots i) / (ρ ⬝ᵥ roots i) := by
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
    exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq _)) (hp _).le) (hp _).le
  have hb := prod_le_prod₀ (s:=univ) (fun i _ => hn i) (fun i _ => hu i)
  unfold WeylProduct at he
  rw [← he,prod_const,card_univ,← pow_mul] at hb
  exact_mod_cast hb

end Kpz.ThermalCurrent
