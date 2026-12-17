import Kpz.ThermalTransport.SingleTrace
import Kpz.ThermalTransport.ColourSum

/-!
# Independent block factors and a tracial projection

A density may contain arbitrary factors on either side of a given
block, provided they act outside that block. If only one site of the
block occurs in an observable, averaging this site against normalized
trace leaves the expectation unchanged.
-/

noncomputable section
open Matrix Finset Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent.Sparse
open Kpz.LaxFamily Kpz.Yangian

namespace Kpz.ThermalTransport.Difference

variable {d n N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {P X Y : Obs d n} {b S T : Finset (Fin n)} {i : Fin n}

/-- The state is a product across the boundary of the specified block. -/
def Factor (V : Rep G (Fin d)) (P : Obs d n) (b : Finset (Fin n)) :=
  ∃ A L R : Obs d n, SpinInvariant V A ∧ OnSites b A ∧ ntr A = 1 ∧
    Avoid (· ∈ b) L ∧ Avoid (· ∈ b) R ∧ P = L * A * R

theorem factor_self (hp : SpinInvariant V P) (hb : OnSites b P)
    (hn : ntr P = 1) : Factor V P b :=
  ⟨P,1,1,hp,hb,hn,Avoid.one,Avoid.one,by rw [Matrix.one_mul,Matrix.mul_one]⟩

theorem Factor.left (hp : Factor V P b) (hx : Avoid (· ∈ b) X) :
    Factor V (X*P) b := by
  obtain ⟨A,L,R,ha,hb,hn,hl,hr,rfl⟩ := hp
  exact ⟨A,X*L,R,ha,hb,hn,hx.mul hl,hr,by simp only [Matrix.mul_assoc]⟩

theorem Factor.right (hp : Factor V P b) (hx : Avoid (· ∈ b) X) :
    Factor V (P*X) b := by
  obtain ⟨A,L,R,ha,hb,hn,hl,hr,rfl⟩ := hp
  exact ⟨A,L,R*X,ha,hb,hn,hl,hr.mul hx,by simp only [Matrix.mul_assoc]⟩

theorem preserve_support (hx : OnSites S X) (i : Fin n) :
    OnSites S ((siteMU i).ptr X) := by
  intro j hj
  by_cases h : j = i
  · subst j
    exact MU.comm_ptr _ _
  exact MU.comm_ptr_of_comm _ _ (siteMU_commutes h) (hx j hj)

variable [NeZero d]

theorem Factor.project (hp : Factor V P b) (hi : i ∈ b)
    (hx : Avoid (· ∈ b.erase i) X) :
    ntr (P*X) = ntr (P*(siteMU i).ptr X) := by
  obtain ⟨A,L,R,ha,hb,hn,hl,hr,rfl⟩ := hp
  have hv (Y : Obs d n) (hy : Avoid (· ∈ b.erase i) Y) :
      ntr (L*A*R*Y) = ntr (R * Y * L) := by
    have hR : Avoid (· ∈ b.erase i) R := hr.mono (fun _ h => (mem_erase.mp h).2)
    have hL : Avoid (· ∈ b.erase i) L := hl.mono (fun _ h => (mem_erase.mp h).2)
    have h := trace_ignore A ((hR.mul hy).mul hL)
    rw [single_trace ha hb i hn,Matrix.one_mul] at h
    rw [Matrix.mul_assoc L A,Matrix.mul_assoc L,ntr_mul_comm L]
    simpa only [Matrix.mul_assoc] using h.symm
  have hy : Avoid (· ∈ b.erase i) ((siteMU i).ptr X) := fun j hj =>
    MU.comm_ptr_of_comm _ _ (siteMU_commutes (mem_erase.mp hj).1) (hx j hj)
  rw [hv _ hx,hv _ hy,← MU.ptr_mul_left _ (hr i hi),← MU.ptr_mul_right _ (hl i hi),
    ntr,ntr,MU.trace_ptr]

theorem Factor.project_left (hp : Factor V P b)
    (hx : OnSites S X) (hy : OnSites T Y)
    (hS : S ∩ b ⊆ {i}) (hT : Disjoint T b) (hi : i ∈ b) :
    ntr (P*(Xᴴ*Y)) = ntr (P*(((siteMU i).ptr X)ᴴ*Y)) := by
  have ha : Avoid (· ∈ b.erase i) X := fun j hj => hx j (fun h =>
    (mem_erase.mp hj).1 (mem_singleton.mp (hS (mem_inter.mpr ⟨h,(mem_erase.mp hj).2⟩))))
  have hb : Avoid (· ∈ b) Y := fun j hj => hy j (fun h => disjoint_left.mp hT h hj)
  rw [hp.project hi (ha.adjoint.mul (hb.mono (fun _ h => (mem_erase.mp h).2))),
    MU.ptr_mul_right _ (hb i hi),MU.ptr_conjTranspose _ (siteMU_star i)]

theorem Factor.project_right (hp : Factor V P b)
    (hx : OnSites S X) (hy : OnSites T Y)
    (hS : Disjoint S b) (hT : T ∩ b ⊆ {i}) (hi : i ∈ b) :
    ntr (P*(Xᴴ*Y)) = ntr (P*(Xᴴ*(siteMU i).ptr Y)) := by
  have ha : Avoid (· ∈ b) X := fun j hj => hx j (fun h => disjoint_left.mp hS h hj)
  have hb : Avoid (· ∈ b.erase i) Y := fun j hj => hy j (fun h =>
    (mem_erase.mp hj).1 (mem_singleton.mp (hT (mem_inter.mpr ⟨h,(mem_erase.mp hj).2⟩))))
  rw [hp.project hi ((ha.adjoint.mono (fun _ h => (mem_erase.mp h).2)).mul hb),
    MU.ptr_mul_left _ (ha.adjoint i hi)]

end Kpz.ThermalTransport.Difference
