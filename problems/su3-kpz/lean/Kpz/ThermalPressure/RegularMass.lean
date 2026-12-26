import Kpz.ThermalPressure.RowLocal
import Kpz.ThermalPressure.MomentumMass
import Kpz.ThermalPressure.BandCut

/-!
# The averaged mass as a function of the momentum

The vector of a list of rows is close to a local observable, so its mass near a momentum is a
Lipschitz function of the momentum. The Lipschitz constant is a power of the number of rows
times the square of the size of the support and of the largest width. The average over the
Poisson lists of a density has therefore the same property, and it is the mean of a hat with the
damped cosine of this density.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Filter Kpz.Profile.Cut
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalDefect.Slots Kpz.Profile Kpz.ThermalRegister Kpz.ThermalHierarchy
open Kpz.ThermalRegister.Casimir (angle angle_pos angle_le_one)
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell MeasureTheory
open scoped Topology InnerProductSpace NNReal

namespace Kpz.ThermalPressure.Kernel
open Joint

/-- The rows of width at most `3N` whose rapidity has an angle of at least `γ`, and which are
long enough for the register estimate. -/
def Admissible {d : ℕ} (T N γ : ℝ) (i : RowIndex d) (u : ℝ) : Prop :=
  Fusion.width i ≤ 3*N ∧ γ ≤ angle (Fusion.width i) u ∧
    T ≤ Fusion.width i*angle (Fusion.width i) u^18

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c : Flows}
  {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}
  {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)}

/-- The arithmetic of a single sample. -/
private lemma mass_arith {C₁ C₂ C₃ ν a N Λ η c w r z h δ m₁ m₂ m₃ m₄ : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hν : 1 ≤ ν) (ha : 1 ≤ a) (hN : 1 ≤ N) (hΛ : 0 ≤ Λ)
    (hη₀ : 0 ≤ η) (hη : η ≤ 2*C₁*a^4/ν) (hc₀ : 0 ≤ c) (hc : c ≤ 3*C₂*a*N) (hw₀ : 0 ≤ w)
    (hw : w ≤ c+η) (hr₀ : 0 ≤ r) (hr : r ≤ C₁*a*Λ) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (h₁ : |m₁-m₂| ≤ η*(c+w)) (h₂ : |m₃-m₄| ≤ η*(c+w))
    (h₃ : |m₂-m₄| ≤ h*δ*(C₃*r^2*w^2)) (hz : z = 3*C₂+2*C₁) :
    |m₁-m₃| ≤ (8*C₁*z + C₃*C₁^2*z^2)*a^10*(h*δ*(Λ^2*N^2) + N/ν) := by
  have hz₀ : 0 ≤ z := by rw [hz]; positivity
  have ha₀ : 0 < a := by linarith
  have hν₀ : 0 < ν := by linarith
  have hN₀ : 0 < N := by linarith
  have ha₄ : a ≤ a^4 := le_self_pow₀ ha (by norm_num)
  have hη' : η ≤ 2*C₁*a^4 := hη.trans (div_le_self (by positivity) hν)
  have hcη : c+η ≤ z*a^4*N := by
    have e₁ : 3*C₂*a*N ≤ 3*C₂*a^4*N := by gcongr
    have e₂ : 2*C₁*a^4 ≤ 2*C₁*a^4*N := le_mul_of_one_le_right (by positivity) hN
    rw [hz]; linarith
  have hcw : c+w ≤ 2*(z*a^4*N) := by linarith
  have e₁ : η*(c+w) ≤ 4*C₁*z*a^8*(N/ν) := by
    calc _ ≤ 2*C₁*a^4/ν*(2*(z*a^4*N)) := by gcongr
      _ = _ := by ring
  have e₂ : h*δ*(C₃*r^2*w^2) ≤ C₃*C₁^2*z^2*a^10*(h*δ*(Λ^2*N^2)) := by
    calc _ ≤ h*δ*(C₃*(C₁*a*Λ)^2*(z*a^4*N)^2) := by
          gcongr
          exact hw.trans hcη
      _ = _ := by ring
  have h₄ : |m₁-m₃| ≤ |m₁-m₂| + |m₂-m₄| + |m₃-m₄| := by
    calc |m₁-m₃| = |(m₁-m₂)+(m₂-m₄)+(-(m₃-m₄))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_neg _).le)
  have h₅ : a^8 ≤ a^10 := pow_le_pow_right₀ ha (by norm_num)
  have e₃ : 4*C₁*z*a^8*(N/ν) ≤ 4*C₁*z*a^10*(N/ν) := by gcongr
  have p₁ : 0 ≤ C₁*z*a^10*(h*δ*(Λ^2*N^2)) := by positivity
  have p₂ : 0 ≤ C₃*C₁^2*z^2*a^10*(N/ν) := by positivity
  linarith [show (8*C₁*z + C₃*C₁^2*z^2)*a^10*(h*δ*(Λ^2*N^2) + N/ν) =
    8*(C₁*z*a^10*(h*δ*(Λ^2*N^2))) + 8*C₁*z*a^10*(N/ν) + C₃*C₁^2*z^2*a^10*(h*δ*(Λ^2*N^2)) +
      C₃*C₁^2*z^2*a^10*(N/ν) by ring]

/-- **The mass of a combination of the vectors of several lists of rows is regular in the
momentum.** The coefficients have absolute value at most one. -/
theorem lists_regular (Y : ExteriorRows hS D hc g v) (hv : v ≠ 0) (J : Type) [Fintype J]
    [Nonempty J] :
    ∃ (T : ℝ) (P : ℕ), ∀ ν : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N γ : ℝ, 2 ≤ N → 1/N ≤ γ → γ ≤ 1 →
      ∀ (L : J → List (RowIndex d × ℝ)) (z : J → ℂ) (l : ℕ), (∀ j, ‖z j‖ ≤ 1) →
        (∀ j, (L j).length ≤ l) → (∀ j, ∀ i ∈ L j, Admissible T N γ i.1 i.2) →
        ∀ {ι' : Type} {O : ι' → g.form.H →L[ℂ] g.form.H} {Ω : Type} [TopologicalSpace Ω]
          [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
          {ρ : C(Ω,ℂ) →⋆ₐ[ℂ] (g.form.H →L[ℂ] g.form.H)} (A : Model g.equilibrium O ρ)
          {k k' h : ℝ}, 0 < h → h ≤ Real.pi → ∀ b : g.form.H,
            b = ∑ j, z j • wordSpin (fun i : RowIndex d × ℝ => (Y.rows.cut i.1 i.2).T)
              (fun i => (Y.rows.cut i.1 i.2).transported) (L j) →
            |A.mass k h b - A.mass k' h b| ≤ C*(1+(l:ℝ))^10*
              (h*|k-k'| *((N^2*(1/γ)^P*Real.log N^2)^2*N^2) + N/N^ν) := by
  obtain ⟨T,P,hloc⟩ := list_local Y.rows hv
  obtain ⟨C₂,hC₂,hspin⟩ := rowSpin_bound hS D hc v hv
  obtain ⟨C₃,hC₃,hmass⟩ := local_mass g
  refine ⟨T,P,fun ν => ?_⟩
  obtain ⟨C₁,hC₁,hloc⟩ := hloc ν
  obtain ⟨q,hq⟩ : ∃ q : ℝ, q = Fintype.card J := ⟨_,rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; exact Nat.cast_nonneg _
  obtain ⟨c₁,hc₁⟩ : ∃ c, c = (1+q)*C₁ := ⟨_,rfl⟩
  obtain ⟨c₂,hc₂⟩ : ∃ c, c = (1+q)*C₂ := ⟨_,rfl⟩
  have hc₁₀ : 0 < c₁ := by rw [hc₁]; positivity
  have hc₂₀ : 0 < c₂ := by rw [hc₂]; positivity
  obtain ⟨z₀,hz₀⟩ : ∃ z, z = 3*c₂+2*c₁ := ⟨_,rfl⟩
  have hz₁ : 0 < z₀ := by rw [hz₀]; positivity
  refine ⟨8*c₁*z₀ + C₃*c₁^2*z₀^2,by positivity,?_⟩
  intro N γ hN hγ hγ₁ L z l hz hl hadm ι' O Ω _ _ _ _ _ ρ A k k' h hh hπ b hb
  have hN₁ : 1 ≤ N := by linarith
  have hγ₀ : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  obtain ⟨V,hV⟩ : ∃ V, V = fun i : RowIndex d × ℝ => (Y.rows.cut i.1 i.2).T := ⟨_,rfl⟩
  obtain ⟨x,hx⟩ : ∃ x, x = fun i : RowIndex d × ℝ => (Y.rows.cut i.1 i.2).transported := ⟨_,rfl⟩
  have hl₀ : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have hl' (j) : ((L j).length:ℝ) ≤ l := by exact_mod_cast hl j
  rw [← hV,← hx] at hb
  have hsum {f : J → ℝ} {c : ℝ} (h : ∀ j, f j ≤ c) : ∑ j, f j ≤ q*c := by
    refine (Finset.sum_le_card_nsmul _ _ c fun j _ => h j).trans (le_of_eq ?_)
    rw [nsmul_eq_mul,Finset.card_univ,hq]
  have hbn : ‖b‖ ≤ 3*c₂*(1+l)*N := by
    rw [hb]
    refine (norm_sum_le _ _).trans ((hsum (c := (1+(l:ℝ))*(3*C₂*N)) fun j => ?_).trans ?_)
    · rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hz j)).trans ?_
      refine (wordSpin_norm (B := 3*C₂*N) (fun i y => ?_) (fun i hi => ?_)).trans ?_
      · rw [hV]; exact (rowMove_norm Y i.1 i.2 y).le
      · rw [hx]
        refine (hspin g Y i.1 i.2).trans ?_
        calc _ ≤ C₂*(3*N) := mul_le_mul_of_nonneg_left (hadm j i hi).1 hC₂.le
          _ = _ := by ring
      · exact mul_le_mul_of_nonneg_right (by linarith [hl' j]) (by positivity)
    · have h₁ : 0 ≤ (1+(l:ℝ))*(3*C₂*N) := by positivity
      rw [hc₂]
      linarith [show 3*((1+q)*C₂)*(1+l)*N = q*((1+(l:ℝ))*(3*C₂*N)) + (1+(l:ℝ))*(3*C₂*N) by ring]
  obtain ⟨Λ,hΛ⟩ : ∃ Λ, Λ = N^2*(1/γ)^P*Real.log N^2 := ⟨_,rfl⟩
  have hΛ₀ : 0 ≤ Λ := by rw [hΛ]; positivity
  choose r w hw hr he using fun j => hloc N γ hN hγ hγ₁ (L j) Prod.fst Prod.snd (hadm j)
  rw [← hΛ] at hr ⊢
  obtain ⟨R,hR⟩ : ∃ R, R = Finset.univ.sup r := ⟨_,rfl⟩
  have hw' : Supported (∑ j, z j • w j) R := by
    refine Finset.sum_induction _ (fun v => Supported v R) (fun _ _ => Supported.add)
      (Submodule.zero_mem _) fun j _ => ((hw j).grow ?_).smul _
    rw [hR]; exact Finset.le_sup (Finset.mem_univ j)
  have hr' : ((R:ℕ):ℝ)+1 ≤ c₁*(1+l)*Λ := by
    obtain ⟨j,-,hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty r
    rw [hR,hj]
    refine (hr j).trans ?_
    have h₁ : C₁ ≤ c₁ := by rw [hc₁]; exact le_mul_of_one_le_left hC₁.le (by linarith)
    gcongr
    exact hl j
  have herr : ‖b - g.form.embed (∑ j, z j • w j)‖ ≤ 2*c₁*(1+(l:ℝ))^4/N^ν := by
    have h₁ : b - g.form.embed (∑ j, z j • w j) =
        ∑ j, z j • (wordSpin V x (L j) - g.form.embed (w j)) := by
      rw [hb,map_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_sub]
    rw [h₁]
    refine (norm_sum_le _ _).trans ((hsum (c := C₁*(1+(l:ℝ))^4/N^ν) fun j => ?_).trans ?_)
    · rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hz j)).trans ?_
      rw [hV,hx]
      refine (he j).trans ?_
      gcongr
      exact hl j
    · have h₂ : 0 ≤ C₁*(1+(l:ℝ))^4/N^ν := by positivity
      rw [hc₁]
      linarith [show 2*((1+q)*C₁)*(1+(l:ℝ))^4/N^ν = q*(C₁*(1+(l:ℝ))^4/N^ν) +
        (2+q)*(C₁*(1+(l:ℝ))^4/N^ν) by ring,mul_nonneg (by linarith : 0 ≤ 2+q) h₂]
  have hwn : ‖g.form.embed (∑ j, z j • w j)‖ ≤ ‖b‖ + ‖b - g.form.embed (∑ j, z j • w j)‖ := by
    calc _ = ‖b - (b - g.form.embed (∑ j, z j • w j))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  exact mass_arith (ν := N^ν) (a := 1+(l:ℝ)) hc₁₀.le hc₂₀.le hC₃.le (one_le_pow₀ hN₁)
    (by linarith) hN₁ hΛ₀ (norm_nonneg _) herr (norm_nonneg _) hbn (norm_nonneg _) hwn
    (by positivity) hr' hh.le (abs_nonneg (k-k')) (A.mass_distance (k := k) hh hπ b _)
    (A.mass_distance (k := k') hh hπ b _) (hmass A hw' hh hπ).2 hz₀

end Kpz.ThermalPressure.Kernel
