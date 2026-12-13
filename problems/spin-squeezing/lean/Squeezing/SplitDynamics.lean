module

public import Squeezing.OneState
public import Squeezing.OrderedQuartic
public import Squeezing.QuarticThermalShiftModel
public import Squeezing.QuarticThermalDefectPlus

@[expose] public section

/-!
# Which curvature is measured by a polarized quench?

A charge-conserving background and a charge-conserving coefficient of
Q² need only have the prepared vector as a common eigenvector. The
curvature read by the quench is the eigenvalue of the latter operator,
even if that eigenvalue has arbitrarily small equilibrium probability.
-/

noncomputable section
namespace Squeezing.QuarticThermal
open ChainOperators ChainProjection Conjecture Exchange GuardHilbert
open HybridCasimir Axial ChargeWave

variable {N : ℕ} {Edge : Type*} [Fintype Edge] {K L H : Op N}

theorem curved_plus {b e : ℝ}
    (hk : K (plusX N) = (e:ℂ) • plusX N)
    (hl : L (plusX N) = (b:ℂ) • plusX N) :
    curved K L (plusX N) = (e:ℂ) • plusX N + profile N (potential N b) (plusX N) := by
  unfold curved
  rw [add_apply,add_apply,mul_apply_eq_comp,hk,hl,add_assoc]
  apply congrArg (fun v : Space N => (e:ℂ) • plusX N + v)
  apply PiLp.ext; intro x
  let m := SpinBath.bathCharge x/2
  change (potential N 0 m:ℂ) * plusX N x +
    ((potential N 1 m:ℂ)*((b:ℂ)*plusX N x) -
    (potential N 0 m:ℂ)*((b:ℂ)*plusX N x)) = (potential N b m:ℂ)*plusX N x
  unfold potential
  push_cast
  ring

/-- No lack of commutation between K and L outside the prepared sector
affects this equality. -/
theorem sector_dynamics {b e : ℝ}
    (hK : Rotational K) (hL : Rotational L)
    (hk : K (plusX N) = (e:ℂ) • plusX N)
    (hl : L (plusX N) = (b:ℂ) • plusX N) (t q : ℝ) :
    squeezeWitness (Protection.schrodinger (curved K L) t (plusX N)) q ↔
    squeezeWitness (state N (wave (potential N b) t)) q :=
  initial_test (curved_conserved hK hL) (curved_plus hk hl) t q

theorem base_plus (l r : Edge → Fin N) (J : Edge → ℝ) :
    base l r J (plusX N) = (((-1/(N:ℝ))*((N:ℝ)*(N+2)/4):ℝ):ℂ) • plusX N := by
  rw [base,add_apply,HybridQuench.exchange_kills_symmetric _ _ _ _ (plusX_symmetric N),
    zero_add,smul_apply,casimir_plusX,smul_smul,Complex.ofReal_mul]

theorem vanishing_floor (hN : 10^10 ≤ N)
    (hH : Commute H (jz N)) {e : ℝ}
    (he : H (plusX N) = (e:ℂ) • plusX N + profile N (potential N 0) (plusX N))
    (t : ℝ) {q : ℝ}
    (h : squeezeWitness (Protection.schrodinger H t (plusX N)) q) :
    (1:ℝ)/10^24 < q := by
  rw [initial_test hH he,←evolution] at h
  have hz : Rotational (0 : Op N) := by
    refine ⟨?_,Commute.zero_left _,Commute.zero_left _,Commute.zero_left _⟩
    intro u v
    change inner ℂ (0 : Space N) v = inner ℂ u (0 : Space N)
    simp
  apply pure_floor hN hz t
  rwa [zero_add]

theorem soft_floor (hN : 10^10 ≤ N) (l r : Edge → Fin N) (J : Edge → ℝ)
    (t : ℝ) {q : ℝ}
    (h : squeezeWitness (Protection.schrodinger (soft l r J) t (plusX N)) q) :
    (1:ℝ)/10^24 < q := by
  refine vanishing_floor hN (soft_conserved l r J) (e:=(-1/(N:ℝ))*((N:ℝ)*(N+2)/4)) ?_ t h
  exact curved_plus (L:=defect l r J) (base_plus l r J) (b:=0)
    (by rw [defect_plusX,Complex.ofReal_zero,zero_smul])

theorem split_plus (l r : Edge → Fin N) (J : Edge → ℝ) :
    split l r J (plusX N) = magnet l r J 0 (plusX N) := by
  have hh := DFunLike.congr_fun (split_projector l r J) (plusX N)
  change split l r J (projector N (plusX N)) = magnet l r J 0 (projector N (plusX N)) at hh
  rwa [projector_fixes _ (plusX_symmetric N)] at hh

theorem split_floor (hN : 10^10 ≤ N) (l r : Edge → Fin N) (J : Edge → ℝ)
    (t : ℝ) {q : ℝ}
    (h : squeezeWitness (Protection.schrodinger (split l r J) t (plusX N)) q) :
    (1:ℝ)/10^24 < q := by
  have he := split_plus l r J
  rw [magnet,add_apply,base_plus] at he
  exact vanishing_floor hN (split_conserved l r J) he t h

theorem shifted_floor (hN : 10^10 ≤ N) (l r : Edge → Fin N) (J : Edge → ℝ)
    (t : ℝ) {q : ℝ}
    (h : squeezeWitness (Protection.schrodinger (shifted l r J) t (plusX N)) q) :
    (1:ℝ)/10^24 < q := by
  refine vanishing_floor hN (shifted_conserved l r J)
    (e:=(-1/(N:ℝ))*((N:ℝ)*(N+2)/4)+1/4) ?_ t h
  rw [shifted,add_apply,smul_apply,projector_fixes _ (plusX_symmetric N),
    split_plus,magnet,add_apply,base_plus,Complex.ofReal_add,add_smul]
  abel

end Squeezing.QuarticThermal
