import Kpz.ThermalCurrent.VertexExpansion
import Kpz.LaxFamily.Create
import Kpz.Rows.ChargeLax

/-!
# The exact contribution of the first vertex

For an arbitrary operator away from a fresh site, the normalized
register trace keeps only its moments against the Lie generators.
For a single spin the resulting multiple of the physical spin is
explicit.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)

theorem vertexMoment_aux {τ : Type} [Fintype τ] [DecidableEq τ] (Y X : Matrix α α ℂ) :
    vertexMoment (auxHom α τ Y) X = ntr (X*Y) • (1 : Matrix τ τ ℂ) := by
  rw [vertexMoment_apply,← map_mul,auxHom_apply]
  exact trL_kron _ _

theorem vertex_spin_moment (A : Rep G α) (v : Fin N → ℝ) (b : Fin N) :
    ntr (A.T b * A.act v) = (A.cT:ℂ) * v b := by
  simp only [Rep.act,Finset.mul_sum,ntr_sum,mul_smul_comm,ntr_smul,A.trace_orth]
  simp [mul_ite,mul_comm]

theorem vertex_Z (s : ℕ) :
    F.Z s = (F.κX:ℂ) • vertexCoupling (F.aux s) S.V.T + (F.c s:ℂ) • 1 := by
  simp [LaxData.Z,LaxData.X,vertexCoupling,auxHom_apply,siteHom_apply,
    ← mul_kronecker_mul]

theorem vertex_Z_loc (s : ℕ) (i : Fin n) :
    thA i (F.Z s) = (F.κX:ℂ) • vertexCoupling (F.aux s) (fun a => loc i (S.V.T a)) +
      (F.c s:ℂ) • 1 := thA_Zof (F.aux s) i _ _

theorem vertex_Z_herm (s : ℕ) (i : Fin n) :
    (thA i (F.Z s))ᴴ = thA i (F.Z s) := by
  have he : (F.Z s)ᴴ = F.Z s := Zof_herm (F.aux s) _ _
  rw [← thA_conjTranspose,he]

include h₁ hs in
theorem vertex_Z_sq (i : Fin n) :
    thA i (F.Z s) * thA i (F.Z s) = (F.W s:ℂ) • 1 := by
  rw [← map_mul,(h₁ s hs).2,map_smul,map_one]

theorem vertex_gate (i : Fin n) :
    (laxGate F h₁ s hs u).Rg i = ((Real.sqrt (u^2+F.W s))⁻¹:ℂ) •
      ((u:ℂ) • 1 + Complex.I • thA i (F.Z s)) := by
  rw [Gate.Rg,laxGate_R,LaxData.R,LaxData.L,map_smul,map_add,map_smul,map_smul,map_one]

theorem vertex_delta_expansion (i : Fin n) (M : Joint (ι s) d n) :
    vertexDelta (laxGate F h₁ s hs u) i M =
      (Complex.I * u / ((u^2+F.W s:ℝ):ℂ)) • adM M (thA i (F.Z s)) -
      ((1/(2*(u^2+F.W s)):ℝ):ℂ) • adM (thA i (F.Z s)) (adM (thA i (F.Z s)) M) :=
  vertex_change (vertex_gate F h₁ hs u i) (vertex_Z_herm F s i)
    (vertex_Z_sq F h₁ hs i) (lax_W_pos F h₁ hs u) M

theorem vertex_delta_trace {i : Fin n} {M : Joint (ι s) d n} (hm : VertexOff S.V i M) :
    ptrA (vertexDelta (laxGate F h₁ s hs u) i M) =
      ((F.κX^2 * S.𝔤.Cadj / (2*(u^2+F.W s)):ℝ):ℂ) •
        ∑ b, loc i (S.V.T b) * ptrA (auxHom (ι s) _ ((F.aux s).T b) * M) :=
  vertex_trace (vertex_gate F h₁ hs u i) (vertex_Z_herm F s i)
    (vertex_Z_sq F h₁ hs i) (lax_W_pos F h₁ hs u) (vertex_Z_loc F s i)
    (vertexSpin_loc S.V i) hm

theorem vertex_single (Y : Matrix (ι s) (ι s) ℂ) :
    ptrA ((laxGate F h₁ s hs u).Rᴴ * auxHom (ι s) _ Y * (laxGate F h₁ s hs u).R -
      auxHom (ι s) _ Y) =
      ((F.κX^2 * S.𝔤.Cadj / (2*(u^2+F.W s)):ℝ):ℂ) •
        ∑ b, ntr ((F.aux s).T b * Y) • S.V.T b := by
  have ht : (laxGate F h₁ s hs u).R =
      ((Real.sqrt (u^2+F.W s))⁻¹:ℂ) • ((u:ℂ) • 1 + Complex.I • F.Z s) := rfl
  have hh : (F.Z s)ᴴ = F.Z s := Zof_herm (F.aux s) _ _
  rw [vertex_trace ht hh (h₁ s hs).2 (lax_W_pos F h₁ hs u) (vertex_Z F s)
    (vertexSpin_rep S.V) (fun _ => aux_site_comm _ _)]
  simp_rw [vertexMoment_aux, mul_smul_comm, Matrix.mul_one]

theorem vertex_single_spin (v : Fin N → ℝ) :
    ptrA ((laxGate F h₁ s hs u).Rᴴ * auxHom (ι s) _ ((F.aux s).act v) *
      (laxGate F h₁ s hs u).R - auxHom (ι s) _ ((F.aux s).act v)) =
      ((F.κX^2 * S.𝔤.Cadj * (F.aux s).cT / (2*(u^2+F.W s)):ℝ):ℂ) • S.V.act v := by
  rw [vertex_single]
  conv_rhs => rw [Rep.act]
  rw [Finset.smul_sum,Finset.smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [vertex_spin_moment,smul_smul,smul_smul]
  congr 1
  push_cast
  ring

end Kpz.ThermalCurrent
