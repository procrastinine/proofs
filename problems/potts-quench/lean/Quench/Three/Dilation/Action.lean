module

public import Quench.Three.Dilation.Branch
public import Quench.Three.Characters.Phases

/-!
# Translation of one complex temperature

After smoothing the dependence on circumference, the exchange law
involves a complex increment in its logarithm. Fixing the second
temperature and translating this logarithm gives a family of functions
stable under inversion and translation of the first temperature.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Complex FourPhase
open scoped Real

abbrev Temp := {z : ℂ // 0 < z.re}

def invert (z : Temp) : Temp := ⟨z.val⁻¹,inverse_pos z.property⟩
def advance (z : Temp) : Temp := ⟨z.val-I,by simpa using z.property⟩
def retreat (z : Temp) : Temp := ⟨z.val+I,by simpa using z.property⟩

theorem invert_invert (z : Temp) : invert (invert z) = z := Subtype.ext (inv_inv _)
theorem retreat_advance (z : Temp) : retreat (advance z) = z := Subtype.ext (sub_add_cancel _ _)

structure Equations where
  F : ℂ → Temp → Temp → ℂ
  part : Index → ℂ → Temp → Temp → ℂ
  full (r z w) : F r z w = ∑ i, part i r z w
  along (i r z w) : part i r (advance z) w = Modular.phases.z i * part i r z w
  exchange (r z w) :
    F (r + log z.val/2 + log w.val/2) (invert z) (invert w) = F r z w
  period (r z w) : F r (advance z) (retreat w) = F r z w

namespace Equations

variable (H : Equations)

def gen (a : ℂ) (w : Temp) (r : ℂ) (z : Temp) := H.F (r+a) z w

def V : Submodule ℂ (ℂ → Temp → ℂ) :=
  Submodule.span ℂ {f | ∃ a w, f = H.gen a w}

def word (a : ℂ) (w : Temp) : H.V :=
  ⟨H.gen a w,Submodule.subset_span ⟨a,w,rfl⟩⟩

theorem stable (A : Module.End ℂ (ℂ → Temp → ℂ))
    (ha : ∀ (a : ℂ) (w : Temp), ∃ b u, A (H.gen a w) = H.gen b u) :
    ∀ f ∈ H.V, A f ∈ H.V := by
  change H.V ≤ H.V.comap A
  apply Submodule.span_le.mpr
  rintro _ ⟨a,w,rfl⟩
  exact Submodule.subset_span (ha a w : A (H.gen a w) ∈ {f | ∃ b u, f = H.gen b u})

def S : Module.End ℂ H.V :=
  let A : Module.End ℂ (ℂ → Temp → ℂ) :=
    { toFun f r z := f (r+log z.val/2) (invert z)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  A.restrict (H.stable A fun a w => by
    refine ⟨a+log w.val/2,invert w,?_⟩
    funext r z
    change H.F (r+log z.val/2+a) (invert z) w = H.F (r+(a+log w.val/2)) z (invert w)
    rw [← H.exchange _ (invert z) w,invert_invert]
    change H.F (r+log z.val/2+a+log z.val⁻¹/2+log w.val/2) z (invert w) = _
    rw [invert_log z.property]
    congr 1
    ring)

def T : Module.End ℂ H.V :=
  let A : Module.End ℂ (ℂ → Temp → ℂ) :=
    { toFun f r z := f r (advance z)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  A.restrict (H.stable A fun a w => by
    refine ⟨a,advance w,?_⟩
    funext r z
    exact (congrArg (H.F (r+a) (advance z)) (retreat_advance w).symm).trans
      (H.period _ _ _))

def Z : Module.End ℂ H.V :=
  let A : Module.End ℂ (ℂ → Temp → ℂ) :=
    { toFun f r z := f (r-π/4*I) z
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  A.restrict (H.stable A fun a w => by
    refine ⟨a-π/4*I,w,?_⟩
    funext r z
    exact congrArg (fun b => H.F b z w)
      (by ring : r-π/4*I+a = r+(a-π/4*I)))

theorem square : H.S^2 = 1 := by
  rw [sq]
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext r z
  change f.val (r+log z.val/2+log z.val⁻¹/2) (invert (invert z)) = f.val r z
  rw [invert_invert,invert_log z.property]
  apply congrArg (fun a => f.val a z)
  ring

theorem cube : (H.S*H.T)^3 = H.Z := by
  rw [pow_succ,sq]
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext r z
  let g (z : Temp) := advance (invert z)
  change f.val (r + log z.val/2 + log (turn z.val)/2 + log (turn (turn z.val))/2)
    (g (g (g z))) = f.val (r-π/4*I) z
  rw [show g (g (g z)) = z from Subtype.ext (third_turn z.property)]
  apply congrArg (fun a => f.val a z)
  linear_combination (1/2:ℂ) * turn_log z.property

theorem ZS : H.Z * H.S = H.S * H.Z := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext r z
  change f.val (r-π/4*I+log z.val/2) (invert z) = f.val (r+log z.val/2-π/4*I) (invert z)
  apply congrArg (fun a => f.val a (invert z))
  ring

theorem ZT : H.Z * H.T = H.T * H.Z := by
  apply LinearMap.ext
  exact fun _ => rfl

end Equations

end Quench.Potts.Three.Magnetic.Dilation
