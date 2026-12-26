import Kpz.ThermalRegister.EdgeGradient
import Kpz.ThermalRegister.PowerAbsorption

/-!
# Absorption from edge gaps alone

At zero rapidity the absorption time is bounded by a fixed
multiple of the squared width times its logarithm. Only adjacent
vertices in the physical tensor graph require a spectral gap.
The constant is uniform in the number and labels of the vertices
within the given edge and size bounds.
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
  {ω ρ ρ₀ : L → ℝ} {W : Matrix α α ℂ} {k : ℝ}

open Filter

variable {T : Type} [Fintype T] {μ : T → L → ℝ}

theorem edge_absorption (S : Setting N d) (B : Rep S.𝔤 (Fin N))
    (G : GradingRoots Γ δ β ω ρ ρ₀ S.𝔤.Cadj)
    (C L₀ : ℝ) (hC : 0 ≤ C) (_hL : 0 ≤ L₀)
    {I₀ : Type} [Fintype I₀] {Γ₀ : LongRoots I₀ L}
    (hp : ∀ i, 0 ≤ ρ ⬝ᵥ Γ₀.γ i)
    (hm : ∀ i, ω ⬝ᵥ μ i = -1 ∨ ω ⬝ᵥ μ i = 0 ∨ ω ⬝ᵥ μ i = 1)
    (ho : ∀ i j, ω ⬝ᵥ μ i = ω ⬝ᵥ μ j → ω ⬝ᵥ μ i ≠ 0 → μ i = μ j)
    (hb : IsAdjoint B) (hw : B.act x*B.act x*B.act x=B.act x)
    (hω : x ⬝ᵥ x = ω ⬝ᵥ ω) :
    ∃ t T : ℝ, 0 < t ∧ ∀ (n : ℕ) (u : ℝ), T ≤ (n:ℝ)*angle n u^18 →
      ∀ {m : ℕ} [NeZero m]
        {A : Rep S.𝔤 (Fin m)} {M : Type} [Fintype M] {P : PairSpectrum A S.V M}
        {root : M} {z : ℝ → M → ℂ} (h : P.Labels root z)
        (Sec : LaxData.Sectors A.T),
        N*A.cT = rootCasimir ρ ((n:ℝ) • ω) →
        PowerRestriction A B x n Γ δ ω ρ ρ₀ μ →
        EdgeGaps P n C L₀ →
        Nonempty (PowerDual (A:=A) Sec n Γ₀ ρ) →
        AbsorbsBoth (A:=A) Sec (spectralGate h u) (spectralGate h (-u))
          (t*(n:ℝ)^2*Real.log (2*n)/angle n u^18) := by
  let D := PowerSpectrum.weightRadius ρ μ S.𝔤.Cadj
  have hs₀ := zero_lt_one.trans_le (spread_one N)
  have hv := raySize_positive G.ray
  have hD : 0 ≤ D := PowerSpectrum.weightRadius_nonneg _ _ _
  obtain ⟨F,T₀,hf,hT₀,hF⟩ := width_range S G.ray.nonzero
    (show 0 < (spread N)^4*raySize ω ρ by positivity)
    C (L₀*spread N) D (leviRank Γ) (orbitCost S Γ δ ω ρ ρ₀ D) (leviRank_pos Γ).le
    (orbitCost_nonneg S G.ray hD) hC hD
  refine ⟨time F (jumpFactor S),max T₀ (4 * leviRadius Γ ρ₀),time_positive S hf,?_⟩
  intro n u hT m _ A M _ P root z h Sec hA hR E V
  have hn := range_positive (hT₀.trans (le_max_left _ (4 * leviRadius Γ ρ₀))) hT
  have hγ := angle_pos hn u
  have hγ₁ := angle_le_one (n:ℝ) u
  have hwid := hF n _ hn.le hγ hγ₁ ((le_max_left _ _).trans hT)
  have hr : 4 * leviRadius Γ ρ₀ ≤ (n:ℝ) := (le_max_right _ _).trans (hT.trans
    (mul_le_of_le_one_right hn.le (pow_le_one₀ hγ.le hγ₁)))
  obtain ⟨⟨H,hH⟩,⟨R,_,⟨T⟩⟩,⟨U,_,Q,⟨W⟩⟩⟩ := hR
  obtain ⟨V⟩ := V
  obtain ⟨g,h₀,h₁,h₂⟩ := W.slopes hm ho
  have he' (i : Fin (Sec.k+1)) (hi : i≠0) := (show (1:ℝ) ≤ 2 by norm_num).trans (V.lower hp i hi)
  have ht (Y : One m) (hY : degree A n x * Y = 0) : H*Y=Y :=
    T.degree_zero hω G.long hb hw G.perp hH hY
  have hc := (ray_bounds G.ray hwid.width hA).1
  have ha := lt_of_lt_of_le (mul_pos G.ray.nonzero (sq_pos_of_pos hn)) hc
  have hg := edge_gradient T hω G.long hb hw G.perp hH P V.casimir ha
    ht hn hr (by rw [hω]; exact hc) he'
  refine (real_hit h G hC hD u hwid
    (E.controlled hg) (Q:=Q) (g:=g) ⟨h₀,h₁,h₂⟩ hb T hω hH hw hA V.casimir he').mono ?_
  have hl : 0 ≤ Real.log (2*n) := Real.log_nonneg (by linarith [hwid.width])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (time_angle (by linarith) hγ hγ₁) (sq_nonneg _)) hl).trans_eq (by ring)

end Casimir

end Kpz.ThermalRegister
