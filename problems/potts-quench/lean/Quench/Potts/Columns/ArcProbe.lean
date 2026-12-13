module

public import Quench.Potts.Columns.ArcPhysical

/-!
# The one-site detector and normalized Gibbs reading
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Arcs

open Heat Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] {n m p l k : ℕ} {a b c β : ℝ}
local notation "X" => (Fin n → C)

open Kubo NormedSpace Protocol
open scoped Matrix.Norms.Operator
variable [Nonempty C] {s r F M : ℝ} {u g h : Fin n → C → ℝ}

def spot (f : C → ℝ) (i : ℤ) := if i = 0 then f else fun _ => 1

omit [Fintype C] [DecidableEq C] [Nonempty C] in
theorem spot_support (f : C → ℝ) : Supported (fun _ => 1) (spot f) 0 := by
  intro i hi
  exact ite_eq_right (by omega)

variable [NeZero n]

omit [Fintype C] [Nonempty C] in
theorem spot_probe (f : C → ℝ) :
    probe (cutField (spot f) n) = Twist.site 0 f := by
  have he : signedIndex (0:Fin n) = 0 := by
    have h := NeZero.pos n
    simp [signedIndex,h]
  have hh (x : X) : (∏ i, cutField (spot f) n i (x i)) = f (x 0) := by
    rw [prod_eq_single 0]
    · simp [cutField,spot,he]
    · intro i _ hi
      have hd : signedIndex i ≠ 0 := fun h => hi (signedIndex_injective n (h.trans he.symm))
      simp [cutField,spot,hd]
    simp
  rw [probe,Twist.site]
  exact congrArg Matrix.diagonal (funext hh)

theorem physical_ratio (β t s : ℝ) (f : C → ℝ) (g : Fin n → C → ℝ) :
    let g' := fun i a => (β*s)*g i a
    Kubo.spatial β (β*t) f n g s =
      (signal β (cutField (spot f) n) g' t).re /
        (signal β (cutField (fun _ _ => 1) n) g' 0).re := by
  dsimp only
  have he : detector (cutField (fun _ (_ : C) => 1) n) = 1 := by
    change embed X (probe (fun _ _ => 1)) = 1
    rw [probe_one,map_one]
  have hh : exp (bias β (fun i a => (β*s)*g i a)) = embed X (segment β (β*s) g) := by
    rw [bias,field_scale,segment,embed_exp]
  have h₁ := mark_reading f (segment β (β*s) g) 1 (β*t)
  rw [one_smul,one_mul] at h₁
  rw [Kubo.spatial,released_eq,prepared_shift,map_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ (Real.exp_pos _).ne',
    signal,signal,freeReading,freeReading,Complex.ofReal_zero,mul_zero,
    motion_zero,he,one_mul,base_motion,detector,spot_probe,hh,Complex.div_ofReal_re,
    Complex.div_ofReal_re,div_div_div_cancel_right₀ (massTrace_pos (base_hermitian _ _ _)).ne',
    embed_trace,Complex.ofReal_re,h₁]

end Quench.Potts.Spatial.Arcs
end
