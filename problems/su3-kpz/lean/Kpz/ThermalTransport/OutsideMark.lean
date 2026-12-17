import Kpz.ThermalTransport.MarkSites
import Kpz.ThermalTransport.IncomingBound

/-!
# Currents outside a local test

Marking the current bond splits off the entire test on every short
mark. To one side the conditional pairing vanishes by spin symmetry.
To the other side the only remaining factor is the operator norm of
the averaged current on the registers.
-/

noncomputable section
open Matrix Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Renewal
open Auxiliary

variable {d n m i j l r k : ℕ} [NeZero d] {η : Bond d} {β M : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {R : Gate α d}
    {q : One d}
    {X : Obs d n} {u : Mark}

theorem right_mark (he : l+r+2 = n) (hm : u ∈ fitting l r) (hk : Mark.width u ≤ k)
    (hx : Within X i j) (hj : j+k ≤ l) (Z : Obs d 2)
    (hb : ‖contract (Mark.matrix η β u)
      (swept R (padL d 0 (Mark.width u) (Mark.left u) 2 Z))‖ ≤ M) :
    ∃ W : Obs d n, freeNorm η β W ≤ M ∧
      ntr (density η β l r n u * (Xᴴ * R.TcU (padL d 0 n l 2 Z))) =
      ntr (density η β l r n u * (Xᴴ * W)) := by
  obtain ⟨hl,hr⟩ := (fit_iff _ _ _).mp hm
  have hlen : (l-Mark.left u)+(Mark.width u+(r-Mark.right u)) = n := by
    unfold Mark.width; omega
  clear he
  subst n
  let a := l-Mark.left u
  let b := r-Mark.right u
  let w := Mark.width u
  let D := tensor (Mark.matrix η β u) (freeState η β b)
  let Y := padL d 0 w (Mark.left u) 2 Z
  let Q := contract D (swept R (front w b Y))
  have ha : j ≤ a := by unfold a; unfold Mark.width at hk; omega
  obtain ⟨X₀,hX₀⟩ := hx 0 a (by omega) (by omega) (by unfold a; omega)
  have hy : padL d 0 (a+(w+b)) l 2 Z = back a (w+b) (front w b Y) := by
    have hw : Mark.left u+2 ≤ w := Mark.bounds u
    rw [back,front,show Y = padL d 0 w (Mark.left u) 2 Z from rfl,
      pad_nested (by omega : 0+w ≤ w+b) hw,zero_add,pad_nested le_rfl (by omega),
      show a+Mark.left u=l from Nat.sub_add_cancel hl]
  have hd : ntr D = 1 := by rw [show D = tensor _ _ from rfl,tensor_ntr,Mark.normalized,freeState_normalized,one_mul]
  have hQ : ‖Q‖ ≤ M := by
    unfold Q D
    rw [swept_front,contract_front _ _ _ (freeState_normalized _ _ _)]
    exact hb
  refine ⟨front a (w+b) (ptrA (registerSweep R Q a)),?_,?_⟩
  · exact (freeNorm_op _ _ _).trans ((Experiment.norm_padL_le (by omega : 0+a ≤ a+(w+b)) _ _).trans
      ((norm_ptrA _).trans ((norm_spin R _ _).trans hQ)))
  rw [density_first,hX₀,hy]
  exact transmit_test R _ D X₀ (front w b Y) hd

theorem left_mark (g : GibbsLimit η β) (hsym : CurrentSymmetry η q R) (m : ℕ)
    (hn : l+r+2 = n) (hm : u ∈ fitting l r) (hk : Mark.width u ≤ k)
    (hx : Within X i j) (hi' : l+k ≤ i) (hj : j ≤ n) :
    ntr (density η β l r n u * (Xᴴ * (R.pow m).TcU
      (padL d 0 n l 2 (g.testBond q)))) = 0 := by
  obtain ⟨hl,hr'⟩ := (fit_iff _ _ _).mp hm
  have hlen : ((l-Mark.left u)+Mark.width u)+(r-Mark.right u) = n := by
    unfold Mark.width; omega
  clear hn
  subst n
  let a := (l-Mark.left u)+Mark.width u
  let b := r-Mark.right u
  have ha : l+2 ≤ a := by unfold a Mark.width; omega
  · obtain ⟨X₀,hX₀⟩ := hx a b (by unfold a; omega) hj le_rfl
    have hy : padL d 0 (a+b) l 2 (g.testBond q) =
        front a b (padL d 0 a l 2 (g.testBond q)) := by
      rw [front,pad_nested (by omega) ha,zero_add]
    rw [density_last,hX₀,hy,separate_test,
      g.swept_zero hsym ha ((RotationInvariant.free η R β _).tensor (RotationInvariant.mark η R β u)) m,
      zero_mul]

end Kpz.ThermalTransport.Renewal
