import Kpz.ThermalCorrected.StripLeft

/-!
# Configurations without a free response

Some configurations have no selected cut between the current and the
measured operator. Their probability is small, but the measured operator
has the size of the register spin. This size cancels because the register
spin has zero trace. When the first edge is closed we may subtract the
register spin, and the difference is controlled by the physical spin between
the two operators. Every open edge has a small factor instead.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b j k l e o s m y : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {W : Steps (Joint (SymIdx 2 s) d n)} {F : Cartesian (Joint (SymIdx 2 s) d n)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Z η β)} {P J : Obs d n} {G : Joint (SymIdx 2 s) d n}
  {Φ Ψ : AddMonoid.End (Joint (SymIdx 2 s) d n)} {Z : Joint (SymIdx 2 s) d n}

lemma spinOn_norm {l k : ℕ} (i : Fin 3) : ‖spinOn S n l k i‖ ≤ (k-l:ℕ)*‖S i‖ := by
  refine (norm_sum_le_of_le _ (n:=fun _ => ‖S i‖) fun x _ => ?_).trans_eq (by simp)
  split
  · exact Kpz.Experiment.norm_loc_op_le _ _
  · rw [norm_zero]
    exact norm_nonneg _

lemma cutWeight_bound (y : ℕ) (hy : y ≤ n) :
    ‖cutWeight Θ m G y‖ ≤ ((law η β Θ).c+(law η β Θ).K)*‖G‖ := by
  have h := selected_weighted (m:=m) (n:=n) (a:=0) (k:=y) η β Θ (by omega)
  exact (Weighted.joint (h.widen le_rfl (by omega)) G).trans (mul_le_mul_of_nonneg_right
    ((Cell.cutMass_le _ _ _).trans ((law η β Θ).upper _)) (norm_nonneg _))

/-- The map does not see the register. -/
def Blind (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) : Prop :=
  ∀ X : Obs d n, ntr (siteHom _ _ X * Φ (axis (spin s) _)) = 0

lemma axis_eq : axis (spin s) (Cfg d n) = auxHom (SymIdx 2 s) (Cfg d n) (spin s 2) := by
  rw [axis,auxHom_apply]

lemma register_mean (X : Obs d n) :
    ntr (siteHom (SymIdx 2 s) _ X * axis (spin s) _) = 0 := by
  have h := contract_ntr (P:=X) (M:=axis (spin s) (Cfg d n))
  rw [site_average,← h]
  have he : contract X (axis (spin s) (Cfg d n)) = ntr X • spin s 2 := by
    rw [axis_eq,contract_aux]
  have hs : ntr (spin s 2) = 0 := by
    have h := congrArg ntr (Symmetric.vector s).xy
    rw [Ring.lie_def,ntr_sub,ntr_mul_comm,sub_self,ntr_smul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero
  rw [he,ntr_smul,hs,mul_zero]

/-- Multiplication by a physical operator from the left. -/
def leftOf (s : ℕ) (J : Obs d n) : AddMonoid.End (Joint (SymIdx 2 s) d n) :=
  AddMonoidHom.mulLeft (siteHom _ _ J)

/-- Multiplication by a physical operator from the right. -/
def rightOf (s : ℕ) (J : Obs d n) : AddMonoid.End (Joint (SymIdx 2 s) d n) :=
  AddMonoidHom.mulRight (siteHom _ _ J)

lemma leftOf_apply (J : Obs d n) (Z : Joint (SymIdx 2 s) d n) :
    leftOf s J Z = siteHom _ _ J * Z := rfl

lemma rightOf_apply (J : Obs d n) (Z : Joint (SymIdx 2 s) d n) :
    rightOf s J Z = Z * siteHom _ _ J := rfl

lemma Blind.left (J : Obs d n) : Blind (leftOf s J) := by
  intro X
  rw [leftOf_apply,← Matrix.mul_assoc,← map_mul]
  exact register_mean _

lemma Blind.right (J : Obs d n) : Blind (rightOf s J) := by
  intro X
  rw [rightOf_apply,← Matrix.mul_assoc,ntr_mul_comm,← Matrix.mul_assoc,← map_mul]
  exact register_mean _

omit [NeZero d] in
lemma turn_fixed {V : unitary (Joint (SymIdx 2 s) d n)} {X : Joint (SymIdx 2 s) d n}
    (h : Commute (V : Joint (SymIdx 2 s) d n) X) : turn V X = X := by
  rw [turn_eq,h.eq,Matrix.mul_assoc]
  have he : (V : Joint (SymIdx 2 s) d n) * ((V⁻¹ : unitary _) : Joint (SymIdx 2 s) d n) = 1 :=
    Unitary.mul_star_self_of_mem V.2
  rw [he,Matrix.mul_one]

namespace Strip
variable (H : Strip W S e ε)
include H

lemma seen_close (ha : a ≤ j) (hj : j ≤ n) :
    ‖seen W j F a 2 - axis (spin s) _‖ ≤ ‖F 2 - axis (spin s) _‖ + 2*((j-a:ℕ)*‖S 2‖) := by
  have h₀ := H.total a j ha hj 2
  obtain ⟨T,hT⟩ : ∃ T : Joint (SymIdx 2 s) d n, T = auxHom _ _ (spin s 2) := ⟨_,rfl⟩
  obtain ⟨Y,hY'⟩ : ∃ Y : Joint (SymIdx 2 s) d n, Y = siteHom _ _ (spinOn S n a j 2) := ⟨_,rfl⟩
  rw [total_eq,← hT,← hY'] at h₀
  rw [axis_eq,← hT,seen]
  obtain ⟨V,hV⟩ : ∃ V, V = (row W a j)⁻¹ := ⟨_,rfl⟩
  have hc : turn V (T+Y) = T+Y := by
    rw [hV]
    exact turn_fixed (inverse_commute h₀)
  rw [← hV]
  have hd : turn V T - T = Y - turn V Y := by
    rw [map_add] at hc
    rw [sub_eq_sub_iff_add_eq_add,hc,add_comm]
  have he : turn V (F 2) - T = turn V (F 2 - T) + (Y - turn V Y) := by
    rw [← hd,map_sub]
    abel
  have hY : ‖Y‖ ≤ (j-a:ℕ)*‖S 2‖ := by
    rw [hY']
    exact (norm_siteHom _ _).trans (spinOn_norm 2)
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (turn_norm _ _).le ((norm_sub_le _ _).trans ?_))
  rw [turn_norm]
  linarith

theorem excess (hc : ∀ i, η.Conserves (S i)) (R : Cluster.Rates (law η β Θ) m)
    (hε : 0 ≤ ε) (hq : 2*ε ≤ R.q) (hF : Probe S j e F)
    (hm : e ≤ m+1) (he : e ≤ o) (ho : 0 < o)
    (hG : Past o G) (hGS : ∀ i, Commute G (totalSpin S n s 0 o i))
    (hy : o ≤ y) (hj : y+e ≤ j) (hn : j ≤ n) {v w : ℝ} (hP : Weighted y n w P)
    (hΦ : ∀ y' ≤ y, Follows y' Φ) (hB : Blind Φ)
    (hv : 0 ≤ v) (hΦ' : ∀ Z, ‖Φ Z‖ ≤ v*‖Z‖) :
    ‖ntr (siteHom _ _ (selected η β Θ m n 0 y * P) * (G * Φ (seen W j F 0 2)))‖ ≤
      w*(v*‖G‖*((law η β Θ).c+(law η β Θ).K)*R.stringMass) *
        (‖F 2 - axis (spin s) _‖ + 2*((j-y:ℕ)*‖S 2‖) + 2*ε*‖F 2‖/R.q) +
      w*‖G‖*v*(2*ε*‖F 2‖)*R.excess*R.stringMass*Real.exp (-(R.c*(y-o:ℕ))) := by
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hw := hP.nonneg_mass
  have hq₀ := R.pos
  have hM := R.stringMass_nonneg
  have hy' := H.seen_step (F:=F) (j:=j) (a:=0) (b:=y) (by omega) hj 2
  have hz := H.seen_later hF hj 2
  have hx := H.expand_left Θ (P:=P) (Φ:=Φ) hc hm he ho hG hGS hy (by omega) hP.left hz hΦ
  have hb := H.open_left (Θ:=Θ) (G:=G) (Φ:=Φ) (Z:=seen W j F y 2) R hε hq hm he hy
    (by omega) hP hv hΦ'
  rw [seen_norm] at hb
  rw [hy',hx]
  refine (norm_add_le _ _).trans (add_le_add ?_ hb)
  have hclose := H.seen_close (F:=F) (a:=y) (by omega) hn
  obtain ⟨D,hD⟩ : ∃ D, D = ‖F 2 - axis (spin s) _‖ + 2*((j-y:ℕ)*‖S 2‖) := ⟨_,rfl⟩
  rw [← hD] at hclose ⊢
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans hclose
  have ht : ∀ l ∈ Cell.strings m (y-o),
      ‖cutWeight Θ m G (y-Cell.total l) *
        ntr (siteHom _ _ (stringAt η β n (y-Cell.total l) l * P) *
          Φ (back W e (y-Cell.total l) l (seen W j F y 2)))‖ ≤
      ((law η β Θ).c+(law η β Θ).K)*‖G‖*(w*(v*((D+2*ε*‖F 2‖/R.q)*R.q^l.length))) := by
    intro l hl
    have hl' := Cell.mem_strings.mp hl
    obtain ⟨z,hz'⟩ : ∃ z, z = y-Cell.total l := ⟨_,rfl⟩
    have hzy : z+Cell.total l = y := by omega
    rw [← hz',norm_mul]
    refine mul_le_mul (cutWeight_bound z (by omega)) ?_ (norm_nonneg _) (by positivity)
    have hs := string_weighted (η:=η) (β:=β) (n:=n) (a:=z) (l:=l) (by omega)
    rw [hzy] at hs
    have hd := hs.mul hP (by omega) (by omega)
    rw [one_mul] at hd
    have hest (Z : Joint (SymIdx 2 s) d n) :
        ‖ntr (siteHom _ _ (stringAt η β n z l * P) * Φ Z)‖ ≤ w*(v*‖Z‖) := by
      exact (hd.joint (Φ Z)).trans (mul_le_mul_of_nonneg_left (hΦ' Z) hw)
    rcases l.eq_nil_or_concat' with rfl|⟨l',x,hx'⟩
    · rw [List.length_nil,pow_zero,mul_one]
      have he : back W e z ([] : List (Cell m)) (seen W j F y 2) = seen W j F y 2 := rfl
      have hs' : seen W j F y 2 = (seen W j F y 2 - axis (spin s) _) + axis (spin s) _ :=
        (sub_add_cancel _ _).symm
      rw [he,hs',map_add,Matrix.mul_add,ntr_add,hB,add_zero]
      refine (hest _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hclose.trans (le_add_of_nonneg_right (by positivity))) hv) hw)
    · refine (hest _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hv) hw)
      have hl₁ : l.length = l'.length+1 := by rw [hx']; simp
      refine (back_norm hε H hm (by omega) _).trans ?_
      rw [seen_norm,hl₁,pow_succ]
      calc
        _ = (2*ε)^l'.length*(2*ε*‖F 2‖) := by ring
        _ ≤ R.q^l'.length*(2*ε*‖F 2‖) := by gcongr
        _ = 2*ε*‖F 2‖/R.q*(R.q^l'.length*R.q) := by field_simp
        _ ≤ _ := by rw [← pow_succ]; gcongr; linarith
  rw [closedLeft]
  refine (norm_sum_le _ _).trans ?_
  have hsum := R.string_sum (Cell.strings m (y-o))
  calc
    _ ≤ ∑ l ∈ Cell.strings m (y-o),
        ((law η β Θ).c+(law η β Θ).K)*‖G‖*w*v*(D+2*ε*‖F 2‖/R.q) *
          (Renewal.weight (Cell.prob (law η β Θ)) l * R.q^l.length *
            Real.exp (R.c*Cell.total l)) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hp : 0 ≤ Renewal.weight (Cell.prob (law η β Θ)) l :=
        weight_nonneg (fun i => (Cell.positive _ i).le) l
      have hx : (1:ℝ) ≤ Real.exp (R.c*Cell.total l) :=
        Real.one_le_exp (mul_nonneg R.tilt.le (Nat.cast_nonneg _))
      rw [norm_smul,Real.norm_of_nonneg hp]
      refine (mul_le_mul_of_nonneg_left (ht l hl) hp).trans ?_
      have hy := le_mul_of_one_le_right (a:=
        ((law η β Θ).c+(law η β Θ).K)*‖G‖*w*v*(D+2*ε*‖F 2‖/R.q) *
          (Renewal.weight (Cell.prob (law η β Θ)) l * R.q^l.length)) (by positivity) hx
      exact (le_of_eq (by ring)).trans (hy.trans_eq (by ring))
    _ ≤ ((law η β Θ).c+(law η β Θ).K)*‖G‖*w*v*(D+2*ε*‖F 2‖/R.q)*R.stringMass := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
