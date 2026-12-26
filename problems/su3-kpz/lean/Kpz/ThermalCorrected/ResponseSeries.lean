import Kpz.ThermalCorrected.StripShift
import Kpz.ThermalCorrected.ClusterTransfer

/-!
# The response as a series over groups of cells

The response of a sweep depends only on the distance to the measured cut
when the chain continues by a fixed length behind that cut. The renewal
equation then relates its values at different distances, and it is solved
by a finite sum over strings of groups of connected cells.
-/

noncomputable section

open Finset

namespace Kpz.ThermalTransport.FiniteRow.Renewal

namespace Lengths

variable {I : Type} {len : I → ℕ} {items : ℕ → Finset I} {κ : I → ℂ} {f g : ℕ → ℂ} {e : ℕ}

/-- The solution of a discrete renewal equation with finitely many terms. -/
theorem renewal (h : Lengths len items)
    (hg : ∀ D, e ≤ D → g D = ∑ i ∈ items (D-e), κ i * g (D-len i) + f D) {D : ℕ} (hD : e ≤ D) :
    g D = ∑ l ∈ strings len items (D-e), weight κ l * f (D-duration len l) := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    rw [h.sum_strings,hg D hD,add_comm]
    refine congrArg₂ (· + ·) (by simp [weight,duration]) (sum_congr rfl fun i hi => ?_)
    have h₁ := h.mem.mp hi
    have h₂ := h.pos i
    rw [ih (D-len i) (by omega) (by omega),Finset.mul_sum,show D-len i-e = D-e-len i by omega]
    refine sum_congr rfl fun l _ => ?_
    rw [total_cons,Nat.sub_add_eq,weight,weight,List.map_cons,List.prod_cons,mul_assoc]

end Lengths

lemma Cluster.lengths (m : ℕ) : Lengths (Cluster.size (m:=m)) (Cluster.upTo m) :=
  ⟨Cluster.mem_upTo,Cluster.lower⟩

end Kpz.ThermalTransport.FiniteRow.Renewal

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a j k l e o s m x y z δ D : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}

/-- The response at distance D, in a chain that ends δ sites behind the
measured cut. -/
def reply (Θ : Scale (Block.Z η β)) (W : ∀ n, Steps (Joint (SymIdx 2 s) d n))
    (S : Cartesian (One d)) (e δ D : ℕ) : ℂ :=
  answer η β Θ (W (D+δ)) D (measuredAt (W (D+δ)) S D e) 0

/-- The source of the renewal equation at distance D. -/
def drive (Θ : Scale (Block.Z η β)) (W : ∀ n, Steps (Joint (SymIdx 2 s) d n))
    (S : Cartesian (One d)) (e m δ D : ℕ) : ℂ :=
  source Θ (W (D+δ)) D e m (measuredAt (W (D+δ)) S D e) 0

/-- The transfer of a group of cells, in a chain of its own length. -/
def ratio (η : Bond d) (β : ℝ) (W : ∀ n, Steps (Joint (SymIdx 2 s) d n)) (e : ℕ)
    (w : Cluster m) : ℂ := passage η β (W (Cluster.size w)) e 0 w

/-- Sweeps in chains of all lengths that have the strip properties. -/
structure Sweeps (W : ∀ n, Steps (Joint (SymIdx 2 s) d n)) (S : Cartesian (One d))
    (e : ℕ) (ε : ℝ) : Prop extends Compatible W where
  strip : ∀ n, Strip (W n) S e ε
  spin : Cartesian.Vector S S
  small : 0 ≤ ε

namespace Sweeps
variable (H : Sweeps W S e ε)
include H

lemma answer_reply (hn : j+δ = n) (ha : a+e ≤ j) (he : e ≤ δ) :
    answer η β Θ (W n) j (measuredAt (W n) S j e) a = reply Θ W S e δ (j-a) := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ j)
  have h := H.answer_shift (S:=S) (η:=η) (β:=β) (Θ:=Θ) (o:=a) (k:=D+δ) (n:=n) (a:=0) (j:=D)
    (by omega) (Nat.zero_le _) (by omega : e ≤ D) (by omega)
  rw [Nat.add_zero] at h
  rw [h,Nat.add_sub_cancel_left]
  rfl

lemma passage_ratio (hm : e ≤ m+1) {w : Cluster m} (hw : a+Cluster.size w ≤ n) :
    passage η β (W n) e a w = ratio η β W e w := by
  have h := H.passage_shift (η:=η) (β:=β) (o:=a) (k:=Cluster.size w) (n:=n) (a:=0) hw hm
    (w:=w) (by omega)
  rwa [Nat.add_zero] at h

theorem reply_renewal (hc : ∀ i, η.Conserves (S i)) (hs : 0 < s) (hm : e ≤ m+1)
    (he : e ≤ δ) (hD : e ≤ D) :
    reply Θ W S e δ D = ∑ w ∈ Cluster.upTo m (D-e),
      Cluster.transfer (law η β Θ) (ratio η β W e) w * reply Θ W S e δ (D-Cluster.size w) +
        drive Θ W S e m δ D := by
  have h := (H.strip (D+δ)).renewal (Θ:=Θ) (m:=m) (a:=0) (j:=D) hc hs
    ((H.strip (D+δ)).measured_probe H.spin hD (by omega)) hm (by omega) (by omega)
  rw [reply,h]
  refine congrArg₂ (· + ·) (sum_congr rfl fun w hw => ?_) rfl
  have hw' := Cluster.mem_upTo.mp hw
  rw [Nat.zero_add,H.passage_ratio hm (by omega),H.answer_reply (δ:=δ) rfl (by omega) he,
    Cluster.transfer,Complex.real_smul,mul_assoc]

/-- The response as a finite sum over strings of groups of cells. -/
theorem reply_series (hc : ∀ i, η.Conserves (S i)) (hs : 0 < s) (hm : e ≤ m+1)
    (he : e ≤ δ) (hD : e ≤ D) :
    reply Θ W S e δ D =
      ∑ l ∈ Lengths.strings Cluster.size (Cluster.upTo m) (D-e),
        Renewal.weight (Cluster.transfer (law η β Θ) (ratio η β W e)) l *
          drive Θ W S e m δ (D-duration Cluster.size l) :=
  (Cluster.lengths m).renewal (fun _ h => H.reply_renewal hc hs hm he h) hD

end Sweeps

end Kpz.ThermalTransport.FiniteRow.SpinMoment
