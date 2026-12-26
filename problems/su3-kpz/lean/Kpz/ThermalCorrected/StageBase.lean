import Kpz.ThermalCorrected.StageStep
import Kpz.ThermalRegister.CurrentSuffix

/-!
# The start of the recursion

Without registers the observable at a cut is the averaged current itself. It is almost orthogonal to all operators on one side of the cut, so both small parts are zero.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Registers
variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι) (X : Network HalfSpin.rows)

/-- Without registers the operators are numbers. -/
theorem amplitude_nil (Q : Mat (Cfg 2 1)) (i l : Fin 2) : R.amplitude X Q [] i l = Q (fun _ => l) (fun _ => i)•(1 : Mat Ω) := by
  ext a b
  change (siteHom Ω (Cfg 2 1) Q) (a,fun _ => l) (b,fun _ => i) = _
  rw [siteHom_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]
  rfl

end Registers

variable {d : ℕ} [NeZero d] {η ξ : Bond d} {S : Cartesian (One d)}

/-- The state of the recursion without registers. -/
theorem stage_base (μ₀ : ℝ) (hη : FlowPair η ξ S) (β : ℝ) {h e : ℕ} (hh : 1 ≤ h) (he : 1 ≤ e) {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} {P : RegisterRows R d e γ} {n : ℕ} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ₀) (z : ℝ)
      (V : Network HalfSpin.rows) (O₀ : Mat (Cfg 2 1)) {N₀ t : ℝ}, (∀ i l, ‖O₀ i l‖ ≤ N₀) → 0 ≤ t → ∀ {s N r ρ k : ℕ}, 1 ≤ k → (h+1)*e+2*r+3 ≤ s → s+N+k+(2*r+4+(h+1)*e)+(h+2)*e ≤ n+1 →
        Stage ξ S β E z h r ρ k s [] List.nodup_nil (N:=N) 0 0 N₀ N₀ 0 0 0 1 (C*N₀*((1/q)^r+t)) 0 (R.amplitude V O₀ [])
          fun x => carried (R.amplitude V O₀ []) (cutFlow η ξ S β Ω n (s+x+k-1) r) := by
  obtain ⟨C,hC,H⟩ := main_orthogonal hη β (RegisterEnds.endSize μ₀) ((h+1)*e) hq
  refine ⟨C+1,by linarith,fun {Ω ι} _ _ _ {R γ P n τ} E z V O₀ {N₀ t} hO₀ ht {s N r ρ k} hk hs hn => ?_⟩
  have hN₀ : 0 ≤ N₀ := (norm_nonneg _).trans (hO₀ (fun _ => 0) (fun _ => 0))
  have hO (i l : Fin 2) : ‖R.amplitude V O₀ [] i l‖ ≤ N₀ := by
    rw [R.amplitude_nil,norm_smul,norm_one,mul_one]
    exact hO₀ _ _
  have hzero {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] (Z : Mat σ) (hZ : Z = 0) : normalizedHS Z ≤ 0 := by
    rw [hZ]
    exact (Kpz.ThermalRegister.Response.hs_le _).trans norm_zero.le
  have hone (y : ℕ) : rowMatrix (P.short h n []) 0 y = 1 := short_nil P h n y
  have hq₀ : 0 ≤ (1/q)^r := pow_nonneg (by have : 0 < q := by linarith
                                           positivity) _
  have hwn : (h+2)*e ≤ n+1 := by omega
  have hw : e ≤ (h+2)*e := Nat.le_mul_of_pos_left e (Nat.succ_pos _)
  have hload : P.load [] ≤ 1 := by simp [RegisterRows.load]
  have hstate : RegisterEnds.stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ₀) h [] ≤ t := by
    rw [RegisterEnds.stateError,show P.load [] = 0 by simp [RegisterRows.load],zero_pow (Nat.succ_ne_zero h),mul_zero,add_zero]
    simpa using ht
  have hT := (P.listRow (n+1) (List.nodup_nil (α:=ι))).system ((h+2)*e)
  refine ⟨fun x => ⟨0,⟨?_,Submodule.zero_mem _,hO,fun i l => ?_,fun i l => ?_,?_,?_⟩⟩,fun L' _ x => ⟨fun i l => ?_,?_⟩,fun b => ⟨0,?_,?_,?_,?_,?_⟩⟩
  · rw [hone,turn_one,add_zero]
  · exact (Kpz.ThermalRegister.Response.hs_le _).trans (hO i l)
  · have h₀ : R.weight z [] = 0 := by simp [Registers.weight]
    have h₁ : ⁅(R.rotor z [] List.nodup_nil).at' 0,Fundamental.scalar (R.amplitude V O₀ [] i l)⁆ = 0 := by
      have h₂ : Fundamental.scalar (R.amplitude V O₀ [] i l) = O₀ (fun _ => l) (fun _ => i)•1 := by
        rw [R.amplitude_nil]
        ext a b : 2
        fin_cases a <;> fin_cases b <;> simp [Fundamental.scalar]
      rw [h₂,lie_smul,Ring.lie_def,mul_one,one_mul,sub_self,smul_zero]
    rw [wobble,Rotor.drift,h₁,h₀,zero_pow (by omega),zero_mul,add_zero]
    exact hzero _ (by ext a b; rfl)
  · exact hzero _ rfl
  · rw [norm_zero]
  · rw [R.amplitude_nil]
    exact fun j _ X => (Commute.one_right _).smul_right _
  · refine Registers.Free.sum _ fun i _ => Registers.Free.sum _ fun l _ => Registers.Free.mul ?_ (Registers.Free.site _)
    rw [R.amplitude_nil]
    exact Registers.Free.aux fun j _ X => (Commute.one_right _).smul_right _
  · intro x; simp
  · intro x
    cases b
    · change turnBy _ (0 : Joint Ω d (n+1)) ∈ box Ω d (n+1) _ _
      rw [show turnBy (rowMatrix (P.short h n []) 0 (n+1)) (0 : Joint Ω d (n+1)) = 0 by simp [turnBy]]
      exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · intro x F hF
    have hx := x.isLt
    have hv : ∃ V, EndEnergy η (P.short h n []) b ((h+1)*e) (RegisterEnds.endSize μ₀) t (E.energy []) V := by
      cases b
      · obtain ⟨V,hV⟩ := E.right_state List.nodup_nil h hload he hwn (by simp)
        exact ⟨V,hV.mono hstate⟩
      · obtain ⟨V,hV⟩ := E.left_state List.nodup_nil h hload hwn (by simp)
        exact ⟨V,hV.mono hstate⟩
    obtain ⟨V',hV'⟩ := hv
    have h₁ := H hT hV' (c := s+x+k-1) (R:=r) (x := if b then 0 else n+1) (by omega) (by omega) (by split <;> omega)
      (by split <;> omega) (R.amplitude V O₀ []) hO F (by rwa [show s+x+k-1+1 = s+x+k by omega])
    rw [show rowMatrix (Window.truncate (P.list (n+1) []) ((h+2)*e)) 0 (if b = true then 0 else n+1) = 1 from hone _,conjTranspose_one,turn_one] at h₁
    rw [show (0 : Fin N → Joint Ω d (n+1)) x = 0 from rfl,sub_zero]
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    gcongr
    linarith
  · intro x; simp [thermalNorm]
  · intro c _; simp [thermalNorm]

end Kpz.ThermalCorrected
