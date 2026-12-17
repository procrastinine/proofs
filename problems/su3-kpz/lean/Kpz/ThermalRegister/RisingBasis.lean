import Kpz.ThermalRegister.RisingLetters
import Kpz.ThermalRegister.RisingCost

/-!
# Local gains for the two families of normalized generators

On T/s and J/s² a commutator gives exactly one derivative divided
by s. The operator norm bound on a derivative of a generator follows
by reading an entry from the normalized coupling. An ordinary spin
operator costs nothing in this commutator whenever the site is fresh
or traced out.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic

open Sparse

variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

variable [NeZero d]
    {D K : ℝ} {Y : Joint α d n}

theorem trace_growth (i : Fin n)
    (hy : Growth (P.directions (Cfg d n)) (2*baseRadius V h) D K Y) :
    Growth (P.directions (Cfg d n)) (2*baseRadius V h) D (d*K) ((SU α i).ptr Y) := by
  refine hy.lift (L:=(SU α i).ptrL) ?_ (joint_trace_norm i) (Nat.cast_nonneg _)
  intro a Z
  have hc : (SU α i).Comm (P.directions (Cfg d n) a) := SU_comm_auxHom i _
  change (SU α i).ptr _ = adM (P.directions (Cfg d n) a) ((SU α i).ptr Z)
  rw [ad_apply,ad_apply,MU.ptr_sub,MU.ptr_mul_left _ hc,MU.ptr_mul_right _ hc]

theorem spin_cost (i : Fin n) (A : One d) :
    Cost (P.directions (Cfg d n)) (2*baseRadius V h) (s:ℝ)⁻¹ i 0 ‖A‖
      (siteHom α _ (loc i A)) := by
  have hg := baseRadius_pos V h
  refine ⟨Growth.constant _ (by positivity) le_rfl
    ((norm_siteHom _ _).trans (Kpz.Experiment.norm_loc_op_le _ _)) (fun _ => aux_site_comm _ _),
    by positivity,?_,?_⟩
  · intro D K Y hy hf
    have hd := hy.radius
    have hk := hy.nonneg
    rw [ad_eq_zero (SU_comm_siteHom hf A).symm]
    exact Growth.constant _ hy.rate (by positivity) (norm_zero.trans_le (by positivity))
      (fun _ => Commute.zero_right _)
  intro D K Y hy
  have hd := hy.radius
  have hk := hy.nonneg
  rw [ad_apply,MU.ptr_sub,cycle_site,sub_self]
  exact Growth.constant _ hy.rate (by positivity) (norm_zero.trans_le (by positivity))
    (fun _ => Commute.zero_right _)

omit [NeZero d] in
lemma differentiated (hs : 1 ≤ s)
    (hy : Growth (P.directions (Cfg d n)) (2*baseRadius V h) D K Y)
    (j : Bool) (a : Fin N) :
    Growth (P.directions (Cfg d n)) (2*baseRadius V h) (D+2*baseRadius V h)
      ((s:ℝ)⁻¹*(D*K)) (adM (auxHom α _ (P.letter j a)) Y) := by
  have hz : (s:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  have he := (hy.diff (j,a)).smul (s:ℂ)⁻¹
  simp only [directions,map_smul,ad_smul_left,norm_inv,Complex.norm_natCast,
    inv_smul_smul₀ hz] at he
  exact he

variable [Nonempty α]

def spinCost (V : Rep G (Fin d)) (h : ℝ) := d + ‖V.T‖ / V.cT * size h

omit [NeZero d] in
lemma spinCost_ge (hv : 0 < V.cT) (hh : 0 < h) : (d:ℝ) ≤ spinCost V h :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (size_pos hh).le)

lemma spinCost_pos (hv : 0 < V.cT) (hh : 0 < h) : 0 < spinCost V h :=
  lt_of_lt_of_le (Nat.cast_pos.mpr (NeZero.pos d)) (spinCost_ge hv hh)

lemma growth_letter (hv : 0 < V.cT) (hs : 1 ≤ s)
    (j : Bool) (a : Fin N) :
    Growth (P.directions τ) (2*baseRadius V h) (baseRadius V h)
      (‖V.T‖ / V.cT * size h) (auxHom α τ (P.letter j a)) := by
  let L := (auxHom α τ).toLinearMap ∘ₗ contract (α:=α) (V.T a)
  have hc (b : Bool × Fin N) (Z : PairM α (Fin d)) :
      L (adM (P.directions (Fin d) b) Z) = adM (P.directions τ b) (L Z) := by
    dsimp only [L,LinearMap.comp_apply,AlgHom.toLinearMap_apply,directions]
    rw [read_ad,ad_apply,ad_apply,map_sub,map_mul,map_mul]
  have hb (Z : PairM α (Fin d)) : ‖L Z‖ ≤ ‖V.T‖ * ‖Z‖ :=
    (norm_register _).trans (read_norm a Z)
  have he := ((P.growth_scaled hs j).lift hc hb (norm_nonneg _)).smul (V.cT:ℂ)⁻¹
  have hz := Complex.ofReal_ne_zero.mpr hv.ne'
  simp only [L,LinearMap.comp_apply,AlgHom.toLinearMap_apply,read_scaled,map_smul,
    inv_smul_smul₀ hz,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv] at he
  exact he.mono le_rfl (le_of_eq (by ring))

theorem letter_cost (hv : 0 < V.cT) (hs : 1 ≤ s)
    (i : Fin n) (j : Bool) (a : Fin N) :
    Cost (P.directions (Cfg d n)) (2*baseRadius V h) (s:ℝ)⁻¹ i (2*baseRadius V h)
      (spinCost V h) (auxHom α _ (P.letter j a)) := by
  have hd := baseRadius_pos V h
  have hM := spinCost_ge hv P.pos
  have h₁ : 1 ≤ spinCost V h :=
    le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) hM
  refine ⟨(P.growth_letter hv hs j a).mono (by linarith)
    (le_add_of_nonneg_left (Nat.cast_nonneg _)),by positivity,?_,?_⟩
  · intro D K Y hy _
    have hD := hy.radius
    have hK := hy.nonneg
    refine (P.differentiated hs hy j a).mono le_rfl ?_
    rw [show (s:ℝ)⁻¹*(D*K) = (s:ℝ)⁻¹*1*D*K by ring]
    gcongr; linarith
  intro D K Y hy
  have hD := hy.radius
  have hK := hy.nonneg
  refine (P.trace_growth i (P.differentiated hs hy j a)).mono le_rfl ?_
  rw [show (d:ℝ)*((s:ℝ)⁻¹*(D*K)) = (s:ℝ)⁻¹*d*D*K by ring]
  gcongr; linarith

def constantPart (s : ℕ) (h : ℝ) (j : Bool) : ℂ :=
  if j then 0 else (s:ℂ)⁻¹ * ((h:ℂ)/2)

omit [NeZero d] [Nonempty α] in
lemma vertex_sum (i : Fin n) (j : Bool) :
    thA i (P.scaled j) = (∑ a, auxHom α _ (P.letter j a) * siteHom α _ (loc i (V.T a))) +
      constantPart s h j • 1 := by
  cases j <;> simp only [scaled,letter,constantPart,Bool.false_eq_true,ite_false,ite_true,
    W,Y,shift,coupling,map_smul,map_add,map_sum,map_one,thA_kron,Finset.smul_sum,
    smul_mul_assoc,smul_add,smul_smul,zero_smul,add_zero]

omit [NeZero d] [Nonempty α] in
lemma shift_bound (hh : 0 < h) (j : Bool) :
    ‖constantPart s h j‖ ≤ (s:ℝ)⁻¹ * (h/2) := by
  cases j <;> simp [constantPart,abs_of_pos hh]
  positivity

def couplingCost (V : Rep G (Fin d)) (h : ℝ) :=
  2 * spinCost V h * Turn.cost V + h/2

lemma couplingCost_pos (hv : 0 < V.cT) (hh : 0 < h) : 0 < couplingCost V h := by
  have ht := Turn.cost_nonneg V
  have hs := spinCost_pos hv hh
  unfold couplingCost
  positivity

theorem scaled_cost (hv : 0 < V.cT) (hs : 1 ≤ s)
    (i : Fin n) (j : Bool) :
    Cost (P.directions (Cfg d n)) (2*baseRadius V h) (s:ℝ)⁻¹ i (2*baseRadius V h)
      (couplingCost V h) (thA i (P.scaled j)) := by
  have hd : 0 ≤ 2*baseRadius V h := by have := baseRadius_pos V h; positivity
  have he : 0 ≤ (s:ℝ)⁻¹ := by positivity
  have hf : ∀ a : Fin N,
      Cost (P.directions (Cfg d n)) (2*baseRadius V h) (s:ℝ)⁻¹ i (2*baseRadius V h)
        (2 * spinCost V h * ‖V.T a‖)
        (auxHom α _ (P.letter j a) * siteHom α _ (loc i (V.T a))) := by
    intro a
    simpa only [add_zero] using (P.letter_cost hv hs i j a).mul (P.spin_cost i (V.T a))
  rw [P.vertex_sum]
  refine ((Cost.sum (s:=univ) hd he hd (fun a _ => hf a)).add
    ((Cost.one _ hd he i hd).smul _)).mono le_rfl ?_
  rw [← Finset.mul_sum,couplingCost,Turn.cost,mul_one]
  have hu : (s:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
  exact add_le_add le_rfl ((shift_bound (s:=s) P.pos j).trans (mul_le_of_le_one_left
    (by have := P.pos; positivity) hu))

end Kpz.ThermalCurrent.Quadratic

