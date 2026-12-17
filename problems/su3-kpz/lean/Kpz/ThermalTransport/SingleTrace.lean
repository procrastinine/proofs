import Kpz.ThermalTransport.DifferenceControl
import Kpz.ThermalState.MarginalSpin

/-!
# Removing a single occupied site from an invariant block

After tracing every other site of an invariant block, the resulting
matrix represents an invariant functional on the one-site algebra.
Irreducibility therefore makes it scalar. This allows a product
expectation to be evaluated with a tracial projection at the lone
occupied site.
-/

noncomputable section
open Matrix Finset Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent.Sparse
open Kpz.LaxFamily Kpz.Yangian

namespace Kpz.ThermalTransport.Difference

variable {d n N : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {P X Y : Obs d n} {b S : Finset (Fin n)} {i : Fin n}

omit [NeZero d] in
theorem comm_trace (hj : i ∉ S) (hx : (siteMU i).Comm X) :
    (siteMU i).Comm (traceSites S X) := by
  induction S using Finset.induction_on with
  | empty => rwa [traceSites_empty]
  | @insert j S hj' ih =>
    simp only [mem_insert,not_or] at hj
    rw [traceSites_insert hj']
    exact MU.comm_ptr_of_comm _ _ (siteMU_commutes hj.1) (ih hj.2)

omit [NeZero d] in
theorem projected (hi : i ∈ S) (X : Obs d n) :
    (siteMU i).Comm (traceSites S X) := by
  rw [← insert_erase hi,traceSites_insert (notMem_erase _ _)]
  exact MU.comm_ptr _ _

theorem trace_ignore (P : Obs d n) (h : ∀ i ∈ S, (siteMU i).Comm Y) :
    ntr (traceSites S P * Y) = ntr (P * Y) := by
  induction S using Finset.induction_on with
  | empty => rw [traceSites_empty]
  | @insert j S hj ih =>
    rw [traceSites_insert hj,← MU.ptr_mul_right _ (h j (by simp)),ntr,
      MU.trace_ptr,← ntr,ih (fun i hi => h i (by simp [hi]))]

theorem trace_mass (P : Obs d n) (S : Finset (Fin n)) :
    ntr (traceSites S P) = ntr P := by
  simpa using trace_ignore (S := S) P (Y := 1) (fun _ _ => MU.comm_one _)

theorem local_at (hx : ∀ j, j ≠ i → (siteMU j).Comm X) :
    ∃ M : One d, X = loc i M := by
  refine ⟨∑ v : Fin n → Lt d, cf v X • fL (v i),?_⟩
  rw [loc_sum]
  conv_lhs => rw [← Kpz.Setting.complete X]
  refine sum_congr rfl fun v _ => ?_
  rw [loc_smul]
  by_cases h : cf v X = 0
  · rw [h,zero_smul,zero_smul]
  have he : (fun j => fL (v j)) = Function.update (fun _ => (1 : One d)) i (fL (v i)) := by
    funext j
    by_cases hj : j = i
    · subst j; rw [Function.update_self]
    have hz : v j = 0 := by
      by_contra hn
      exact h (cf_zero_site (hx _ hj) hn)
    rw [Function.update_of_ne hj,hz,fL_zero]
  rw [Fv,he,tpv_update_one]

theorem schur_functional {M : One d}
    (h : ∀ a, ∀ Q : One d, ntr (M * adM (V.T a) Q) = 0) :
    M = ntr M • 1 := by
  obtain ⟨z,hz⟩ := V.irred M (by
    intro a
    ext i j
    have h₁ := h a (Matrix.single j i 1)
    rw [ad_apply,Matrix.mul_sub,← Matrix.mul_assoc,
      ← Matrix.mul_assoc M _ (V.T a),ntr_sub,ntr_mul_comm _ (V.T a),← Matrix.mul_assoc,
      ntr,ntr,trace_mul_single,trace_mul_single] at h₁
    have h₀ : (Fintype.card (Fin d):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simpa using (mul_left_cancel₀ (inv_ne_zero h₀) (sub_eq_zero.mp h₁)))
  rw [hz,ntr_smul,ntr_one,mul_one]

theorem single_trace (hp : SpinInvariant V P) (hb : OnSites b P)
    (i : Fin n) (hn : ntr P = 1) :
    traceSites (b.erase i) P = 1 := by
  have hc (j : Fin n) (hj : j ≠ i) : (siteMU j).Comm (traceSites (b.erase i) P) := by
    by_cases h : j ∈ b
    · exact projected (mem_erase.mpr ⟨hj,h⟩) _
    · exact comm_trace (notMem_mono (erase_subset ..) h) (hb j h)
  obtain ⟨M,hM⟩ := local_at hc
  have he : ∀ a, ∀ Q : One d, ntr (M * adM (V.T a) Q) = 0 := by
    intro a Q
    rw [← ntr_loc i,← loc_mul_loc,← hM,trace_ignore P]
    · exact hp.loc_ad i a Q
    · exact fun j hj => comm_loc_of_ne (mem_erase.mp hj).1.symm _
  have hz := trace_mass P (b.erase i)
  rw [hM,ntr_loc,hn] at hz
  rw [hM,schur_functional (V := V) he,hz,one_smul,loc_one]

end Kpz.ThermalTransport.Difference
