import Kpz.ThermalCorrected.MeanLocal
import Kpz.Profile.ScatterMiddleHS

/-!
# Thermal size and Hilbert-Schmidt size on an interval

For an operator on an interval of a chain the thermal norm is at most a constant times the normalized Hilbert-Schmidt norm. The constant is
exponential in the length of the interval, and it depends neither on the length of the chain nor on the size of the registers.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow Kpz.ThermalState.Amplification
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ} [NeZero d]

/-- A bound for the relative weight of two energies, explicit in the number of the bonds and in the size of the interaction. -/
theorem Growth.ratio_size {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : ℕ → Finset (Fin n)} {A : Finset (Fin (n+1))} {M : ℕ}
    (h : Growth U A M) (η : Bond d) (S : Finset (Fin n)) (t : ℝ) {X Y : Joint α d (n+1)} {B : ℝ} {r : ℕ} (hr : (U 0).card ≤ r)
    (hX : OnSites A X) (hY : OnSites A Y) (hx : ‖X‖ ≤ B) (hy : ‖Y‖ ≤ B) :
    ‖energyRatio η S t X Y‖ ≤ 2*Real.exp (2*(|t| * (r*‖η.h‖+B))+2*(2*(|t| * (M*‖η.h‖)))*Real.exp (2*(|t| * (M*‖η.h‖)))) := by
  obtain ⟨N,hN⟩ := h.full
  have hu := (h.pair_layers η S t hX hY).bounded N
  rw [Growth.pairEnergy_corner,corner_norm,corner_norm,norm_one,one_mul] at hu
  have hb : 0 ≤ B := (norm_nonneg _).trans hx
  have hc : ‖direct (Growth.pairEnergy η S U t X Y 0)‖ ≤ |t| * (r*‖η.h‖+B) := by
    refine direct_norm _ (by positivity) (fun b => ?_)
    rw [Growth.pairEnergy,norm_smul,Real.norm_eq_abs,abs_neg,layerEnergy]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_siteHom _ _).trans
      ((h.energy_size η S 0).trans ?_)) ?_)) (abs_nonneg _)
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact_mod_cast hr
    · cases b
      · exact hx
      · exact hy
  have h₁ : layerRatio η S U t X Y N = energyRatio η S t X Y := by simp only [layerRatio,layerEnergy,energyRatio,hN,inter_univ]
  rw [h₁] at hu
  refine hu.trans ?_
  gcongr

/-- The thermal size of an operator on sites that do not occur in the energy. -/
theorem gibbs_free {n p L : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] (hp : p+L ≤ n) {H : Obs d n} (hH : Hᴴ = H)
    (h : ∀ j ∈ between n p (p+L), (siteMU j).Comm H) (β : ℝ) {X : Joint α d n} (hX : X ∈ box α d n p (p+L)) :
    thermalNorm (siteHom α _ H) β X = normalizedHS X := by
  have ho : p+(L+0) ≤ n := by omega
  obtain ⟨Z,rfl⟩ := exists_place (α:=α) (k:=L) (l:=0) ho (X:=X) hX
  have h₁ : (siteHom α (Cfg d n) H)ᴴ = siteHom α _ H := by rw [conjTranspose_siteHom,hH]
  have h₂ : thermalNorm (siteHom α _ H) β (place α ho Z)^2 = normalizedHS Z^2 := by
    rw [thermalNorm_sq _ _ _ h₁,normalizedHS_sq,← Matrix.star_eq_conjTranspose,← map_star,← map_mul,gibbs_place ho hH h]
    rfl
  have h₃ : normalizedHS (place α ho Z) = normalizedHS Z := normalizedHS_hom (place α ho) Z
  rw [h₃]
  exact (sq_eq_sq₀ (thermalNorm_nonneg _ _ _) (normalizedHS_nonneg _)).mp h₂

/-- The thermal size of an operator on an interval. -/
theorem window_size (η : Bond d) (β B : ℝ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {n p L : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {V X : Joint α d (n+1)}, p+L ≤ n+1 →
    Vᴴ = V → V ∈ box α d (n+1) p (p+L) → ‖V‖ ≤ B → X ∈ box α d (n+1) p (p+L) → thermalNorm (cutEnergy η α V) β X ≤ c^(L+1)*normalizedHS X := by
  let b := |β| * ‖η.h‖
  let c₁ := 2*(2*(|β| * ((2:ℕ)*‖η.h‖)))*Real.exp (2*(|β| * ((2:ℕ)*‖η.h‖)))
  have hb : 0 ≤ b := by positivity
  have hc₁ : 0 ≤ c₁ := by positivity
  let c := 2*Real.exp (4*b+2*(|β| * |B|)+6*b+c₁)
  have hc : 1 ≤ c := by
    have := Real.one_le_exp (by positivity : 0 ≤ 4*b+2*(|β| * |B|)+6*b+c₁)
    simp only [c]
    linarith
  refine ⟨c,hc,fun {n p L α} _ _ _ {V X} hp hV hs hB hX => ?_⟩
  let Y := -siteHom α (Cfg d (n+1)) (energyNear η n p (p+L))
  let H := reference η α n p (p+L)
  let K := cutEnergy η α V
  have hg := interval_growth (n:=n) (p-1) (p+L+1)
  have hr : (bondsNear n (p-1) (p+L+1) 0).card ≤ L+3 := (bondsNear_card _ _).trans (by omega)
  have hYs : OnSites (between (n+1) (p-1) (p+L+1)) Y := near_sites η α p (p+L)
  have hVs : OnSites (between (n+1) (p-1) (p+L+1)) V := OnSites.mono hs (between_mono (by omega) (by omega))
  have hYn : ‖Y‖ ≤ (L+1)*‖η.h‖+|B| := (near_norm η α p (p+L)).trans (by
    rw [Nat.add_sub_cancel_left]
    push_cast
    linarith [abs_nonneg B])
  have hVn : ‖V‖ ≤ (L+1)*‖η.h‖+|B| := (hB.trans (le_abs_self B)).trans (by linarith [(by positivity : 0 ≤ ((L:ℝ)+1)*‖η.h‖)])
  have hH : H = siteHom α _ (bondEnergy η univ)+Y := reference_eq η α (by omega)
  have hout := outer_energy η (n:=n) p L
  have hherm : (energyBefore η n p+energyAfter η n (p+L))ᴴ = energyBefore η n p+energyAfter η n (p+L) := hout.window.herm'
  have hHh : Hᴴ = H := by
    change (siteHom α _ _)ᴴ = siteHom α _ _
    rw [conjTranspose_siteHom,hherm]
  have hKh : Kᴴ = K := cutEnergy_herm η hV
  have hfree : ∀ j ∈ between (n+1) p (p+L), (siteMU j).Comm (energyBefore η n p+energyAfter η n (p+L)) := hout.window.outside
  have hcom : Commute H X := (OnSites.commute_physical hX hfree).symm
  have hprice : 2*Real.exp (2*(|β| * ((L+3:ℕ)*‖η.h‖+((L+1)*‖η.h‖+|B|)))+2*(2*(|β| * ((2:ℕ)*‖η.h‖)))*Real.exp (2*(|β| * ((2:ℕ)*‖η.h‖)))) ≤ c^(L+1) := by
    have k₀ : (0:ℝ) ≤ L := Nat.cast_nonneg L
    have k₁ : 2*(|β| * ((L+3:ℕ)*‖η.h‖+((L+1)*‖η.h‖+|B|)))+c₁ ≤ ((L+1:ℕ):ℝ)*(4*b+2*(|β| * |B|)+6*b+c₁) := by
      have e₁ : 0 ≤ (L:ℝ)*b := by positivity
      have e₂ : 0 ≤ (L:ℝ)*(|β| * |B|) := by positivity
      have e₃ : 0 ≤ (L:ℝ)*c₁ := by positivity
      push_cast
      simp only [b] at *
      nlinarith
    have k₂ : (2:ℝ) ≤ 2^(L+1) := by
      rw [pow_succ]
      linarith [one_le_pow₀ (one_le_two : (1:ℝ) ≤ 2) (n:=L)]
    simp only [c]
    rw [mul_pow,← Real.exp_nat_mul]
    exact mul_le_mul k₂ (Real.exp_le_exp.mpr k₁) (Real.exp_pos _).le (by positivity)
  have s₁ : ‖shift K H β‖ ≤ c^(L+1) := by
    have k₁ : shift K H β = energyRatio η univ β V Y := by rw [hH]; rfl
    rw [k₁]
    exact (hg.ratio_size η univ β hr hVs hYs hVn hYn).trans hprice
  have s₂ : ‖shift H K β‖ ≤ c^(L+1) := by
    have k₁ : shift H K β = energyRatio η univ β Y V := by rw [hH]; rfl
    rw [k₁]
    exact (hg.ratio_size η univ β hr hYs hVs hYn hVn).trans hprice
  let D := c^(L+1)
  have hD : 0 ≤ D := by positivity
  have hXs : Xᴴ ∈ box α d (n+1) p (p+L) := OnSites.star hX
  have g₁ : ‖ThermalState.partition H β/ThermalState.partition K β‖ ≤ D := by
    have k₁ := gibbs_shift (K:=K) (β:=β) hHh 1
    rw [Matrix.one_mul,gibbs_one _ _ hHh,mul_one] at k₁
    rw [← k₁]
    exact (norm_gibbs_le K _ β hKh).trans s₂
  have g₂ : gibbs K β (Xᴴ*X) = ThermalState.partition H β/ThermalState.partition K β*gibbs H β (X*(shift K H β*Xᴴ)) := by
    have k₁ : Xᴴ*X = Xᴴ*X*shift K H β*shift H K β := by rw [Matrix.mul_assoc _ (shift K H β),shift_inverse,Matrix.mul_one]
    have k₂ : Commute H Xᴴ := (OnSites.commute_physical hXs hfree).symm
    rw [k₁,gibbs_shift hHh,Matrix.mul_assoc,gibbs_cycle H Xᴴ _ β k₂,Matrix.mul_assoc]
  have g₃ : ‖gibbs H β (X*(shift K H β*Xᴴ))‖ ≤ D*normalizedHS X^2 := by
    have k₁ := gibbs_cauchy H Xᴴ (shift K H β*Xᴴ) β hHh
    rw [← thermalNorm_sq _ _ _ hHh,← thermalNorm_sq _ _ _ hHh,conjTranspose_conjTranspose] at k₁
    have k₂ : thermalNorm H β Xᴴ = normalizedHS X := by
      rw [show H = siteHom α _ (energyBefore η n p+energyAfter η n (p+L)) from rfl,gibbs_free hp hherm hfree β hXs]
      exact Profile.Scatter.hs_adjoint X
    have k₃ : thermalNorm H β (shift K H β*Xᴴ) ≤ D*normalizedHS X := by
      refine (thermalNorm_left H β _ _ hHh).trans ?_
      rw [k₂]
      exact mul_le_mul_of_nonneg_right s₁ (normalizedHS_nonneg _)
    have k₄ := normalizedHS_nonneg X
    have k₅ := thermalNorm_nonneg H β (shift K H β*Xᴴ)
    refine le_of_sq_le_sq (k₁.trans ?_) (by positivity)
    rw [k₂]
    calc _ ≤ normalizedHS X^2*(D*normalizedHS X)^2 := by gcongr
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (mul_nonneg hD (normalizedHS_nonneg _))
  rw [thermalNorm_sq _ _ _ hKh]
  refine (Complex.re_le_norm _).trans ?_
  change ‖gibbs K β (Xᴴ*X)‖ ≤ _
  rw [g₂,norm_mul]
  exact (mul_le_mul g₁ g₃ (norm_nonneg _) hD).trans_eq (by ring)

end Kpz.ThermalCorrected
