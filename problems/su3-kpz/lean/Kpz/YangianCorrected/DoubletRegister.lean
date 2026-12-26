import Kpz.YangianCorrected.DoubletFormal
import Kpz.YangianCorrected.ScalarFactor

/-!
# A register and one doublet

For a doublet at rapidity u the formal matrix of the register is the gate,
multiplied by a power series with numerical coefficients.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Fundamental.Braid Symmetric Axis Rotor
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Rotor
variable {α : Type} [Fintype α] [DecidableEq α]

theorem flatten_of (Y : PairM α (Fin 2)) : flatten (Matrix.of fun i k => entry i k Y) = Y := rfl

theorem flatten_spin (i : Axis) :
    flatten (T i : Block (Mat α)) = siteHom α (Fin 2) ((T i : Block ℂ)) := by
  ext ⟨a,j⟩ ⟨b,k⟩
  rw [siteHom_apply,kronecker_apply]
  change (T i : Block (Mat α)) j k a b = _
  cases i <;> fin_cases j <;> fin_cases k <;> simp [T]

theorem map_twist {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (q j : Triple A) (i : Axis) :
    φ (twist q j i) = twist (φ ∘ q) (φ ∘ j) i := by
  cases i <;> simp [twist,map_sub,map_mul,map_ofNat]

theorem flatten_total (s : ℕ) :
    regSpin (Fin 2) s+sitSpin s (T : Triple (Block ℂ)) =
      flatten ∘ (Fundamental.lift (generators (symRep 2 s))+T) := by
  funext i
  change _ = flatten (Fundamental.scalar (generators (symRep 2 s) i)+T i)
  rw [map_add,flatten_scalar,flatten_spin]
  rfl

theorem flatten_vector (s : ℕ) (u : ℂ) :
    sitSpin s (u•T : Triple (Block ℂ)) = u•(flatten (α:=SymIdx 2 s) ∘ T) := by
  funext i
  change siteHom _ _ (u•(T i : Block ℂ)) = u•flatten (T i)
  rw [flatten_spin,map_smul]

theorem flatten_register (s : ℕ) :
    regSpin (Fin 2) s = flatten ∘ Fundamental.lift (generators (symRep 2 s)) :=
  funext fun i => (flatten_scalar (generators (symRep 2 s) i)).symm

theorem flatten_doublet (s : ℕ) :
    sitSpin s (T : Triple (Block ℂ)) = flatten (α:=SymIdx 2 s) ∘ T :=
  funext fun i => (flatten_spin i).symm

/-- The formal matrix of a doublet is the gate times a numerical series. -/
theorem formal_doublet {s : ℕ} (hs : 0 < s) (u : ℂ) {M : ℕ → Block (Mat (Fin 2))}
    (hm : Solution (T : Triple (Block ℂ)) (u•T) M) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ formal M s =
      PowerSeries.map (flatten (α:=SymIdx 2 s)).toRingHom (line s u)*numbers _ c := by
  let F := (flatten (α:=SymIdx 2 s)).toRingHom
  have hP := formal_sends hm hs
  have hQ := (line_sends s u hs).map F
  have e₁ : F ∘ (Fundamental.lift (generators (symRep 2 s))+T) =
      regSpin (Fin 2) s+sitSpin s (T : Triple (Block ℂ)) := (flatten_total s).symm
  have e₂ : F ∘ (Braid.slope s•Fundamental.lift (generators (symRep 2 s))) =
      Braid.slope s•regSpin (Fin 2) s := by
    rw [flatten_register]
    exact funext fun i => map_smul (flatten (α:=SymIdx 2 s)) _ _
  have ht (i : Axis) : F (twist (Fundamental.lift (generators (symRep 2 s))) T i) =
      twist (regSpin (Fin 2) s) (sitSpin s (T : Triple (Block ℂ))) i := by
    rw [map_twist,flatten_register,flatten_doublet]
    rfl
  have hu (i : Axis) : F ((u•T : Triple (Block (Mat (SymIdx 2 s)))) i) =
      sitSpin s (u•T : Triple (Block ℂ)) i := by
    rw [flatten_vector]
    exact map_smul (flatten (α:=SymIdx 2 s)) _ _
  have e₃ : F ∘ (u•T+twist (Fundamental.lift (generators (symRep 2 s))) T) =
      sitSpin s (u•T : Triple (Block ℂ))+twist (regSpin (Fin 2) s) (sitSpin s T) := by
    funext i
    rw [Function.comp_apply,Pi.add_apply,map_add,hu,ht]
    rfl
  have e₄ : F ∘ (u•T-twist (Fundamental.lift (generators (symRep 2 s))) T) =
      sitSpin s (u•T : Triple (Block ℂ))-twist (regSpin (Fin 2) s) (sitSpin s T) := by
    funext i
    rw [Function.comp_apply,Pi.sub_apply,map_sub,hu,ht]
    rfl
  rw [e₁,e₂,e₃,e₄] at hQ
  let R := PowerSeries.mk fun n => (-direction s u)^n
  refine hP.scalar hQ (R:=PowerSeries.map F R) ?_ ?_ fun Y h₁ h₂ => ?_
  · rw [← map_mul,show line s u*R = 1 from line_right _,map_one]
  · rw [← map_mul,show R*line s u = 1 from line_left _,map_one]
  have hf : Function.Injective F := fun X Z h => by
    ext i k : 1
    exact congrArg (entry i k) h
  obtain ⟨X,rfl⟩ : ∃ X, F X = Y := ⟨Matrix.of fun i k => entry i k Y,flatten_of Y⟩
  have h₃ (i : Axis) : Commute (Fundamental.lift (generators (symRep 2 s)) i) X := by
    have h := (h₁ i).eq
    rw [Pi.smul_apply,smul_mul_assoc,mul_smul_comm] at h
    have h' := smul_right_injective _ (slope_ne hs) h
    rw [flatten_register] at h'
    exact hf (by rw [map_mul,map_mul];exact h')
  obtain ⟨z,hz⟩ := number_of_commute s h₃ fun i => by
    have h := (h₂ i).eq
    rw [← e₁] at h
    have h' : (Fundamental.lift (generators (symRep 2 s)) i+T i)*X =
        X*(Fundamental.lift (generators (symRep 2 s)) i+T i) := hf (by rw [map_mul,map_mul];exact h)
    have h'' : Commute (Fundamental.lift (generators (symRep 2 s)) i+T i) X := h'
    simpa only [add_sub_cancel_left] using h''.sub_left (h₃ i)
  refine ⟨z,?_⟩
  rw [hz]
  exact (map_smul (flatten (α:=SymIdx 2 s)) z 1).trans (by rw [map_one])

end Rotor
end Kpz.Yangian.Corrected
