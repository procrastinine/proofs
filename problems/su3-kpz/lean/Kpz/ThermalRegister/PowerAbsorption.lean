import Kpz.ThermalRegister.SpinAbsorption
import Kpz.ThermalCurrent.VertexPowerDual
import Kpz.ThermalCurrent.VertexPowerSpectrum

/-!
# A uniform absorption time from fixed weight lists

The physical weight list fixes the gaps. The adjoint list has three
slopes and one weight on each outer slope. The Levi decomposition
of the register gives the degree estimate for the opposite bands.
All constants are fixed before the width and the register are chosen.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]
  {Γ : LongRoots I L} {δ : J → L → ℝ} {β : K → L → ℝ}
  {ω ρ ρ₀ : L → ℝ}

open Filter

variable {M U T : Type} [Fintype M] [Fintype U] [Fintype T]
    {P : PairSpectrum A S.V M} {root : M} {z : ℝ → M → ℂ}
    {Q : PairSpectrum A B U} {μ : T → L → ℝ}
    {m n : ℕ} {ν : Fin (m+1) → L → ℝ}

theorem site_gaps (E : PowerSite P root n ω ρ ν)
    (hs : 4 * PowerSite.radius ρ ν ≤ n) :
    SiteGaps P n (2*PowerSite.radius ρ ν) ((m:ℝ)+1) 1 := by
  refine ⟨E.edge, le_rfl, ?_, ?_⟩
  · rw [mul_one]
    exact separated_gradient (by positivity) (E.separation hs)
  rw [one_pow,mul_one]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast E.card) 4

/-- The data involving the auxiliary representation alone, apart
from its full Casimir and its product with the dual. -/
def PowerRestriction (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N)) (x : Fin N → ℝ)
    (n : ℕ) (Γ : LongRoots I L) (δ : J → L → ℝ) (ω ρ ρ₀ : L → ℝ)
    (μ : T → L → ℝ) : Prop :=
  (∃ H : Matrix α α ℂ, WeightLine A n x H) ∧
  (∃ (R : Type) (_ : Fintype R), Nonempty (LeviBranch A B x n Γ δ ω ρ₀ R)) ∧
  (∃ (U : Type) (_ : Fintype U) (Q : PairSpectrum A B U),
    Nonempty (PowerSpectrum Q n ω ρ μ S.𝔤.Cadj))

/-- A width-independent coefficient suffices simultaneously for every
physical spectrum with the indicated labels. -/
theorem power_absorption (S : Setting N d) (B : Rep S.𝔤 (Fin N))
    (G : GradingRoots Γ δ β ω ρ ρ₀ S.𝔤.Cadj) (ν : Fin (m+1) → L → ℝ)
    {I₀ : Type} [Fintype I₀] {Γ₀ : LongRoots I₀ L}
    (hp : ∀ i, 0 ≤ ρ ⬝ᵥ Γ₀.γ i)
    (hm : ∀ i, ω ⬝ᵥ μ i = -1 ∨ ω ⬝ᵥ μ i = 0 ∨ ω ⬝ᵥ μ i = 1)
    (ho : ∀ i j, ω ⬝ᵥ μ i = ω ⬝ᵥ μ j → ω ⬝ᵥ μ i ≠ 0 → μ i = μ j)
    (hb : IsAdjoint B) (hw : B.act x*B.act x*B.act x=B.act x)
    (hω : x ⬝ᵥ x = ω ⬝ᵥ ω) :
    ∃ C T : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : ℝ), T ≤ (n:ℝ)*angle n u^18 →
      ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        {A : Rep S.𝔤 α} {M : Type} [Fintype M] {P : PairSpectrum A S.V M}
        {root : M} {z : ℝ → M → ℂ} (h : P.Labels root z)
        (Sec : LaxData.Sectors A.T),
        N*A.cT = rootCasimir ρ ((n:ℝ) • ω) →
        PowerRestriction A B x n Γ δ ω ρ ρ₀ μ →
        Nonempty (PowerSite P root n ω ρ ν) →
        Nonempty (PowerDual (A:=A) Sec n Γ₀ ρ) →
        AbsorbsBoth (A:=A) Sec (spectralGate h u) (spectralGate h (-u))
          (C*(n:ℝ)^2*Real.log (2*n)/angle n u^18) := by
  let D := PowerSpectrum.weightRadius ρ μ S.𝔤.Cadj
  have hD : 0 ≤ D := PowerSpectrum.weightRadius_nonneg _ _ _
  have hr := PowerSite.radius_nonneg ρ ν
  obtain ⟨F,T₀,hf,hT₀,hF⟩ := width_range S G.ray.nonzero (raySize_positive G.ray)
    (2*PowerSite.radius ρ ν) ((m:ℝ)+1) D (leviRank Γ) (orbitCost S Γ δ ω ρ ρ₀ D)
    (leviRank_pos Γ).le (orbitCost_nonneg S G.ray hD) (by positivity) hD
  refine ⟨time F (jumpFactor S),max T₀ (4 * PowerSite.radius ρ ν),time_positive S hf,?_⟩
  intro n u hT α _ _ _ A M _ P root z h Sec hA hR E V
  have hn := range_positive (hT₀.trans (le_max_left _ (4 * PowerSite.radius ρ ν))) hT
  have hγ := angle_pos hn u
  have hγ₁ := angle_le_one (n:ℝ) u
  have hwid := hF n _ hn.le hγ hγ₁ ((le_max_left _ _).trans hT)
  have hsep : 4 * PowerSite.radius ρ ν ≤ (n:ℝ) := (le_max_right _ _).trans (hT.trans
    (mul_le_of_le_one_right hn.le (pow_le_one₀ hγ.le hγ₁)))
  obtain ⟨⟨H,hH⟩,⟨R,_,⟨T⟩⟩,⟨U,_,Q,⟨W⟩⟩⟩ := hR
  obtain ⟨E⟩ := E
  obtain ⟨V⟩ := V
  obtain ⟨g,h₀,h₁,h₂⟩ := W.slopes hm ho
  have hwid' : WidthRange S (ω ⬝ᵥ ω) ((1:ℝ)^4*raySize ω ρ)
      (2*PowerSite.radius ρ ν) ((m:ℝ)+1) D (leviRank Γ)
        (orbitCost S Γ δ ω ρ ρ₀ D) (F/angle n u^6) n (angle n u) := by simpa using hwid
  refine (real_hit h G (by positivity) hD u hwid'
    (site_gaps E hsep) (Q:=Q) (g:=g) ⟨h₀,h₁,h₂⟩ hb T hω hH hw hA V.casimir
    (fun i hi => le_trans (by norm_num) (V.lower hp i hi))).mono ?_
  have hl : 0 ≤ Real.log (2*n) := Real.log_nonneg (by linarith [hwid.width])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (time_angle (by linarith) hγ hγ₁) (sq_nonneg _)) hl).trans_eq (by ring)

end Casimir

end Kpz.ThermalRegister
