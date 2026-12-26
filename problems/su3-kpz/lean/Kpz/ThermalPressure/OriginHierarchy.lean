import Kpz.ThermalPressure.OriginRemainder
import Kpz.ThermalPressure.OriginCells

/-!
# The Taylor coefficients of a row in the thermal Hilbert space

The recursion for the Taylor coefficients of finite sweeps passes to the rows on the thermal
Hilbert space, because the error of the Taylor polynomials is uniform in the length of the
chain. The conserved charges act on local vectors as commutators, and a flow is a finite
combination of them. The coefficient of order `n + 1` of the row is therefore determined by
the coefficients up to order `n` and the first `n + 1` charges.
-/

noncomputable section

open Matrix Filter Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.LaxFamily Kpz.Setting
open Kpz.ThermalTransport Kpz.ThermalState Kpz.Rows.Finite
open Kpz.Yangian Kpz.Yangian.Cells Kpz.Yangian.Range.Row Kpz.Yangian.Periodic
open Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.Origin

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
  (Q : RationalSquare V)

/-! ### The charges on local vectors -/

section Charges

/-- The commutator with a flow in a box around the support of a local vector. -/
theorem flow_sites {e : Flows} (he : width e + 1 ≤ m) {s n : ℕ} {a : Loc (d^m)}
    (ha : Supported a s) (hn : s + 2 ≤ n) :
    boxSites ((Q.cellEnergy he).Kloc a) n =
      Q.flow (m*(2*n+1)) e * boxSites a n - boxSites a n * Q.flow (m*(2*n+1)) e := by
  obtain ⟨A,hA⟩ : ∃ A, A = toMat (-(n:ℤ)) (2*n+1) (a : Hs (d^m)) := ⟨_,rfl⟩
  have hemb : (a : Hs (d^m)) = emb (-(n:ℤ)) (2*n+1) A := by
    rw [hA,emb_toMat]
    refine (EL_of_mem (HL_mono ?_ ha)).symm
    intro x hx
    simp only [Iv,Set.mem_setOf_eq] at hx ⊢
    push_cast at hx ⊢
    omega
  have hL : 4 ≤ 2*n+1 := by omega
  -- the energy of the box
  have hK : (Q.cellEnergy he).Kfun (a : Hs (d^m)) = emb (-(n:ℤ)) (2*n+1)
      ((Q.cellEnergy he).HZ 0 (2*n+1) * A - A * (Q.cellEnergy he).HZ 0 (2*n+1)) := by
    have hZ : (Q.cellEnergy he).HZ (-(n:ℤ)) (2*n+1) = (Q.cellEnergy he).HZ 0 (2*n+1) := by
      simpa using (Q.cellEnergy he).HZ_shift 0 (-(n:ℤ)) (2*n+1)
    rw [← hZ]
    conv_lhs => rw [hemb]
    refine (Q.cellEnergy he).K_emb_frame _ _ _ (a := -(s:ℤ)) (r := 2*s+1) ?_ (by omega)
      (by push_cast; omega)
    rw [← hemb]
    exact ha
  -- the bond across the ends of the box commutes with the vector
  have hloc (j : Fin (2*n+1)) (hj : j = 0 ∨ j = Fin.last (2*n)) (B : One (d^m)) :
      Commute A (loc j B) := by
    rw [hA]
    apply commute_loc_of_comm
    apply comm_toMat ha
    simp only [Iv,Set.mem_setOf_eq,not_and_or,not_le,not_lt]
    rcases hj with hj | hj
    · left; rw [hj]; simp only [Fin.val_zero]; omega
    · right; rw [hj]; simp only [Fin.val_last]; push_cast; omega
  have hh := (Q.localTerm (Nat.le_of_succ_le he)).bond_herm
  have hlast : Commute A (link hL (Q.localTerm (Nat.le_of_succ_le he)).bond (Fin.last (2*n))) := by
    apply commute_pair
    · exact hloc _ (Or.inr rfl)
    · refine hloc _ (Or.inl ?_)
      apply Fin.ext
      rw [Fin.val_add,Fin.val_last,Fin.val_one',Nat.mod_eq_of_lt (show 1 < 2*n+1 by omega),
        Nat.mod_self]
      rfl
  have hZ : (Q.cellEnergy he).HZ 0 (2*n+1) = cellMap d m (2*n+1) (Q.flow (m*(2*n+1)) e) -
      link hL (Q.localTerm (Nat.le_of_succ_le he)).bond (Fin.last (2*n)) := by
    have h₁ : cellMap d m (2*n+1) (Q.flow (m*(2*n+1)) e) = Periodic.hamiltonian hL
        (Q.localTerm (Nat.le_of_succ_le he)).bond := Q.flow_grouped (Nat.le_of_succ_le he) hL
    rw [h₁,show Q.cellEnergy he = openBond hh from rfl,HZ_all,← open_sum hL hh,Periodic.hamiltonian,
      Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,unwrapped,if_pos rfl,add_zero,add_sub_cancel_right]
    exact Finset.sum_congr rfl fun i _ => if_neg (Fin.castSucc_ne_last i)
  have hY : boxSites a n = (cellMap d m (2*n+1)).symm A := by rw [hA]; rfl
  change (cellMap d m (2*n+1)).symm (toMat (-(n:ℤ)) (2*n+1) ((Q.cellEnergy he).Kfun a)) = _
  rw [hK,toMat_emb,AlgEquiv.symm_apply_eq,hY,map_sub,map_mul,map_mul,AlgEquiv.apply_symm_apply,
    hZ,Matrix.sub_mul,Matrix.mul_sub,hlast.eq]
  abel

/-- The derivation of local vectors by the conserved charge of order `j`. It is defined for the
charges whose range fits in a cell. -/
def chargeVector (m : ℕ) [NeZero m] (j : ℕ) (a : Loc (d^m)) : Loc (d^m) :=
  if h : width (axis j) + 1 ≤ m then Complex.I • (Q.cellEnergy h).Kloc a else 0

lemma axis_width (j : ℕ) : width (axis j) = j + 2 := by
  unfold width axis
  rw [Finsupp.support_single_ne_zero _ one_ne_zero,Finset.sup_singleton]

omit [NeZero m] in
lemma boxSites_smul (c : ℂ) (a : Loc (d^m)) (n : ℕ) : boxSites (c • a) n = c • boxSites a n := by
  unfold boxSites
  rw [← map_smul]
  congr 1
  exact toMat_smul _ _ _

lemma charge_sites {j : ℕ} (hj : j + 3 ≤ m) {s n : ℕ} {a : Loc (d^m)}
    (ha : Supported a s) (hn : s + 2 ≤ n) :
    boxSites (chargeVector Q m j a) n = chargeAction Q j (boxSites a n) := by
  have h : width (axis j) + 1 ≤ m := by rw [axis_width]; omega
  unfold chargeVector
  rw [dif_pos h,boxSites_smul,flow_sites Q h ha hn,Q.flow_axis]
  rfl

omit [NeZero m] in
lemma supported_grow {a : Loc (d^m)} {s t : ℕ} (ha : Supported a s) (h : s ≤ t) : Supported a t :=
  HL_mono (fun x hx => by
    simp only [Iv,Set.mem_setOf_eq] at hx ⊢
    push_cast at hx ⊢
    omega) ha

lemma charge_supported {s : ℕ} {a : Loc (d^m)} (ha : Supported a s) (j : ℕ) :
    Supported (chargeVector Q m j a) (s+1) := by
  unfold chargeVector
  split_ifs with h
  · apply Submodule.smul_mem
    have h₁ := (Q.cellEnergy h).Kfun_mem ha
    refine HL_mono ?_ h₁
    intro x hx
    simp only [Iv,Set.mem_setOf_eq] at hx ⊢
    push_cast at hx ⊢
    omega
  · exact Submodule.zero_mem _

end Charges

/-! ### Vectors of the box -/

section Place

variable {η : Bond (d^m)} {β : ℝ} (g : GibbsLimit η β)

/-- The vector of an operator of the box in the thermal Hilbert space. -/
def place (n : ℕ) : ChainOp d (m*(2*n+1)) →ₗ[ℂ] g.form.H :=
  g.form.embed ∘ₗ boxVector n ∘ₗ (cellMap d m (2*n+1)).toLinearMap

omit [NeZero m] in
lemma place_norm (n : ℕ) (X : ChainOp d (m*(2*n+1))) : ‖place g n X‖ ≤ ‖X‖ := embed_box_le g X

omit [NeZero m] in
lemma place_box {s n : ℕ} {a : Loc (d^m)} (ha : Supported a s) (hn : s ≤ n) :
    place g n (boxSites a n) = g.form.embed a := by
  change g.form.embed (boxVector n (cellMap d m (2*n+1) ((cellMap d m (2*n+1)).symm _))) = _
  rw [AlgEquiv.apply_symm_apply]
  exact congrArg _ (boxVector_matrix (supported_grow ha hn))

variable {α : Type} [Fintype α] [DecidableEq α] {Γ : ℝ → Gate α d}

omit [NeZero m] in
lemma place_apply (n : ℕ) (X : ChainOp d (m*(2*n+1))) :
    place g n X = g.form.embed (boxVector n (cellMap d m (2*n+1) X)) := rfl

omit [NeZero m] in
lemma sweep_box (hΓ : ∀ u {r : ℕ} (Y : ChainOp d r), (Γ u).TcU Y = (physicalGate Q u).TcU Y)
    (u : ℝ) (a : Loc (d^m)) (n : ℕ) :
    finiteSweep (cellGate (Γ u) m) a n =
      boxVector n (cellMap d m (2*n+1) ((physicalGate Q u).TcU (boxSites a n))) := by
  apply Subtype.ext
  change emb _ _ ((cellGate (Γ u) m).TcU (toMat (-(n:ℤ)) (2*n+1) (a : Hs (d^m)))) = emb _ _ _
  rw [← hΓ u,← tcu_cellGate,boxSites,AlgEquiv.apply_symm_apply]

omit [NeZero m] in
lemma place_sweep (hΓ : ∀ u {r : ℕ} (Y : ChainOp d r), (Γ u).TcU Y = (physicalGate Q u).TcU Y)
    (u : ℝ) (a : Loc (d^m)) (n : ℕ) :
    g.form.embed (finiteSweep (cellGate (Γ u) m) a n) =
      place g n ((physicalGate Q u).TcU (boxSites a n)) := by
  rw [sweep_box Q hΓ,place_apply]

omit [NeZero m] in
/-- The box matrix of a vector on `[-s, s]` acts as the identity on the other cells. -/
lemma box_free {s n : ℕ} {a : Loc (d^m)} (ha : Supported a s) (k : Fin (m*(2*n+1)))
    (hk : k.val < m*(n-s) ∨ m*(n+s+1) ≤ k.val) (A : Matrix (Fin d) (Fin d) ℂ) :
    Commute (boxSites a n) (loc k A) := box_idle ha k hk A

end Place

/-! ### The coefficients in the thermal Hilbert space -/

section Coefficients

variable {η : Bond (d^m)} {β : ℝ} (g : GibbsLimit η β)
  {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {Γ : ℝ → Gate α d}

/-- The windows of the box around the support of a vector on `[-s, s]`. -/
lemma window_room {s n k : ℕ} (hn : s + k + 1 ≤ n) :
    k + 1 ≤ m*(n-s) ∧ m*(n-s) ≤ m*(2*n+1) ∧ m*(n+s+1) + k + 1 ≤ m*(2*n+1) ∧
      m*(n-s) + m*(2*s+1) = m*(n+s+1) := by
  have hm : 1 ≤ m := NeZero.one_le
  refine ⟨?_,Nat.mul_le_mul_left m (by omega),?_,?_⟩
  · calc
      k + 1 ≤ 1*(n-s) := by omega
      _ ≤ m*(n-s) := Nat.mul_le_mul_right _ hm
  · have h₁ : m*(n+s+1) + m*(n-s) = m*(2*n+1) := by rw [← mul_add]; congr 1; omega
    have h₂ : k + 1 ≤ m*(n-s) := calc
      k + 1 ≤ 1*(n-s) := by omega
      _ ≤ m*(n-s) := Nat.mul_le_mul_right _ hm
    omega
  · rw [← mul_add]; congr 1; omega

/-- The support of a sweep at zero rapidity, in cells. -/
lemma zero_support {s n : ℕ} {a : Loc (d^m)} (ha : Supported a s) (hn : s + 2 ≤ n) :
    emb (-(n:ℤ)) (2*n+1) (cellMap d m (2*n+1) ((physicalGate Q 0).TcU (boxSites a n))) ∈
      HL (Iv (-((s+1:ℕ):ℤ)) (2*(s+1)+1)) := by
  obtain ⟨h₁,h₂,-,-⟩ := window_room (m := m) (s := s) (n := n) (k := 0) (by omega)
  have hm : 1 ≤ m := NeZero.one_le
  have h := cell_support (d := d) (m := m) (L := 2*n+1) (lo := n-s) (hi := n+s+1)
    (Y := (physicalGate Q 0).TcU (boxSites a n)) ?_ (-(n:ℤ))
  · refine HL_mono ?_ h
    intro x hx
    simp only [Iv,Set.mem_setOf_eq] at hx ⊢
    push_cast [show s ≤ n by omega] at hx ⊢
    omega
  · intro k hk A
    rw [← sweepJet_zero]
    refine sweepJet_idle Q (n := 0) h₂ (box_free ha) h₁ k ?_ A
    rcases hk with hk | hk
    · left; omega
    · right
      have : m*(n+s+1+1) = m*(n+s+1) + m := by ring
      omega

variable (hΓ : ∀ u {r : ℕ} (Y : ChainOp d r), (Γ u).TcU Y = (physicalGate Q u).TcU Y)

include hΓ in
/-- The sweeps at zero rapidity of a local vector do not depend on the box once it is large. -/
lemma zero_stable (a : Loc (d^m)) :
    ∃ w : Loc (d^m), ∀ᶠ n in atTop, finiteSweep (cellGate (Γ 0) m) a n = w := by
  obtain ⟨s,hs⟩ := a.2
  have ha : Supported a s := hs
  have h₁ := finiteSweep_eq (cellGate (Γ 0) m) a
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp h₁
  obtain ⟨T,hT⟩ : ∃ T, T = (cellGate (Γ 0) m).Trow (a : Hs (d^m)) := ⟨_,rfl⟩
  refine ⟨truncBox 0 (s+1) T,?_⟩
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop (s+2)] with n hn hn'
  have hk := hn₀ n hn
  rw [← hT] at hk
  have hsupp := zero_support Q ha hn'
  rw [hk]
  have hmem : (finiteSweep (cellGate (Γ 0) m) a n : Hs (d^m)) ∈
      HL (Iv (-((s+1:ℕ):ℤ)) (2*(s+1)+1)) := by
    rw [sweep_box Q hΓ]
    exact hsupp
  have hsub : Iv (0 - ((s+1:ℕ):ℤ)) (2*(s+1)+1) ∩ Iv (0 - (n:ℤ)) (2*n+1) =
      Iv (0 - ((s+1:ℕ):ℤ)) (2*(s+1)+1) := by
    ext x
    simp only [Iv,Set.mem_inter_iff,Set.mem_setOf_eq]
    push_cast
    omega
  apply Subtype.ext
  have h₂ := EL_of_mem hmem
  rw [hk] at h₂
  rw [← h₂]
  change EL _ (EL (Iv (0 - (n:ℤ)) (2*n+1)) T) = EL (Iv (0 - ((s+1:ℕ):ℤ)) (2*(s+1)+1)) T
  rw [show (-((s+1:ℕ):ℤ)) = 0 - ((s+1:ℕ):ℤ) by ring,EL_EL_inter,hsub]

/-- The recursion for the coefficients in the box. -/
lemma place_succ {k s n : ℕ} (hk : k + 3 ≤ m) {a : Loc (d^m)} (ha : Supported a s)
    (hn : s + 2*k + 2 ≤ n) :
    place g n (sweepJet Q _ (k+1) (boxSites a n)) = ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) • place g n (sweepJet Q _ i (boxSites (chargeVector Q m (k-i) a) n)) := by
  obtain ⟨h₁,h₂,h₃,-⟩ := window_room (m := m) (s := s) (n := n) (k := 2*k+1) (by omega)
  rw [sweepJet_succ Q h₂ (by omega) (by omega) (box_free ha),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,charge_sites Q (by omega) ha (by omega)]

include hΓ in
/-- The coefficients do not depend on the box once it is large. -/
theorem jet_stable (k : ℕ) (hk : k + 2 ≤ m) (a : Loc (d^m)) :
    ∃ w : g.form.H, ∀ᶠ n in atTop, place g n (sweepJet Q _ k (boxSites a n)) = w := by
  induction k using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    rcases k with _ | k
    · obtain ⟨w,hw⟩ := zero_stable Q hΓ a
      refine ⟨g.form.embed w,hw.mono fun n hn => ?_⟩
      rw [sweepJet_zero,← place_sweep Q g hΓ,hn]
    · obtain ⟨s,hs⟩ := a.2
      have ha : Supported a s := hs
      choose! w hw using fun i (hi : i < k+1) => ih i hi (by omega) (chargeVector Q m (k-i) a)
      refine ⟨∑ i ∈ Finset.range (k+1), (k.choose i : ℂ) • w i,?_⟩
      have h₁ : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1),
          place g n (sweepJet Q _ i (boxSites (chargeVector Q m (k-i) a) n)) = w i :=
        (Filter.eventually_all_finset _).mpr fun i hi => hw i (Finset.mem_range.mp hi)
      filter_upwards [h₁,eventually_ge_atTop (s+2*k+2)] with n hn hn'
      rw [place_succ Q g (by omega) ha hn']
      exact Finset.sum_congr rfl fun i hi => by rw [hn i hi]

/-- The coefficient of order `k` of a row at zero rapidity, on a local vector. -/
def rowJet (k : ℕ) (a : Loc (d^m)) : g.form.H :=
  if h : k + 2 ≤ m then (jet_stable Q g hΓ k h a).choose else 0

lemma rowJet_eventually {k : ℕ} (hk : k + 2 ≤ m) (a : Loc (d^m)) :
    ∀ᶠ n in atTop, place g n (sweepJet Q _ k (boxSites a n)) = rowJet Q g hΓ k a := by
  unfold rowJet
  rw [dif_pos hk]
  exact (jet_stable Q g hΓ k hk a).choose_spec

/-- **The recursion for the coefficients of a row**, in terms of the conserved charges. -/
theorem rowJet_succ {k : ℕ} (hk : k + 3 ≤ m) (a : Loc (d^m)) :
    rowJet Q g hΓ (k+1) a = ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) • rowJet Q g hΓ i (chargeVector Q m (k-i) a) := by
  obtain ⟨s,hs⟩ := a.2
  have ha : Supported a s := hs
  have h₁ : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1),
      place g n (sweepJet Q _ i (boxSites (chargeVector Q m (k-i) a) n)) =
        rowJet Q g hΓ i (chargeVector Q m (k-i) a) :=
    (Filter.eventually_all_finset _).mpr fun i hi =>
      rowJet_eventually Q g hΓ (by have := Finset.mem_range.mp hi; omega) _
  obtain ⟨n,hn,hn',hn''⟩ := ((rowJet_eventually Q g hΓ (k := k+1) (by omega) a).and
    (h₁.and (eventually_ge_atTop (s+2*k+2)))).exists
  rw [← hn,place_succ Q g hk ha hn'']
  exact Finset.sum_congr rfl fun i hi => by rw [hn' i hi]

omit [NeZero m] in
lemma place_taylor (n K : ℕ) (f : ℕ → ChainOp d (m*(2*n+1))) (u : ℝ) :
    place g n (taylorSum K f u) = taylorSum K (fun k => place g n (f k)) u := by
  unfold taylorSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => LinearMap.map_smul_of_tower _ _ _

variable (T : ℝ → g.form.H →L[ℂ] g.form.H)
  (hT : ∀ u a, Tendsto (fun n => g.form.embed (finiteSweep (cellGate (Γ u) m) a n)) atTop
    (𝓝 (T u (g.form.embed a))))

include hT in
/-- At zero rapidity the coefficient is the row itself. -/
lemma rowJet_zero (hm : 2 ≤ m) (a : Loc (d^m)) : rowJet Q g hΓ 0 a = T 0 (g.form.embed a) := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hT 0 a)
  filter_upwards [rowJet_eventually Q g hΓ (k := 0) (by omega) a] with n hn
  rw [← hn,sweepJet_zero,← place_sweep Q g hΓ]

include hT in
/-- **The Taylor polynomials of a row in the thermal Hilbert space.** -/
theorem row_taylor {K : ℕ} (hK : K + 2 ≤ m) (a : Loc (d^m)) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧ ∀ u : ℝ, |u| ≤ u₀ →
      ‖T u (g.form.embed a) - taylorSum K (fun k => rowJet Q g hΓ k a) u‖ ≤ C*|u|^(K+1) := by
  obtain ⟨s,hs⟩ := a.2
  have ha : Supported a s := hs
  obtain ⟨C,u₀,hC,hu₀,-,h⟩ := sweep_remainder Q K (m*(2*s+1)+1+K)
  refine ⟨C*‖boxMatrix s a‖,u₀,by positivity,hu₀,fun u hu => ?_⟩
  refine le_of_tendsto (((hT u a).sub_const _).norm) ?_
  have h₁ : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (K+1),
      place g n (sweepJet Q _ k (boxSites a n)) = rowJet Q g hΓ k a :=
    (Filter.eventually_all_finset _).mpr fun k hk =>
      rowJet_eventually Q g hΓ (by have := Finset.mem_range.mp hk; omega) _
  filter_upwards [h₁,eventually_ge_atTop (s+K+1)] with n hn hn'
  obtain ⟨h₂,h₃,h₄,h₅⟩ := window_room (m := m) (s := s) (n := n) (k := K) hn'
  have h₆ := h (r := m*(2*n+1)) (p := m*(n-s)) (q := m*(n+s+1)) (Y := boxSites a n) h₃
    (by omega) h₂ (by omega) (by omega) (box_free ha) u hu
  have e : taylorSum K (fun k => rowJet Q g hΓ k a) u =
      place g n (taylorSum K (fun k => sweepJet Q _ k (boxSites a n)) u) := by
    rw [place_taylor]
    exact Finset.sum_congr rfl fun k hk =>
      congrArg (fun x => (u^k/(k.factorial:ℝ)) • x) (hn k hk).symm
  rw [e,place_sweep Q g hΓ,← map_sub]
  refine (place_norm g n _).trans (h₆.trans ?_)
  have h₇ := box_norm ha (show s ≤ n by omega)
  gcongr

end Coefficients

/-! ### The time derivative -/

section Time

variable {c : Flows} (hc : width c + 1 ≤ m) {β : ℝ} (g : GibbsLimit (Q.cellEnergy hc) β)

/-- **The time derivative of a local vector** is the combination of the charges of the flow. -/
theorem flow_derivative (a : Loc (d^m)) :
    HasDerivAt (fun t => g.form.U t (g.form.embed a))
      (∑ j ∈ c.support, (c j : ℂ) • g.form.embed (chargeVector Q m j a)) 0 := by
  have h := g.form.deriv a 0
  rw [g.form.group.zero,one_apply_eq_self] at h
  refine h.congr_deriv ?_
  obtain ⟨s,hs⟩ := a.2
  have ha : Supported a s := hs
  obtain ⟨n,hn⟩ : ∃ n, n = s + 2 := ⟨_,rfl⟩
  have hK : Supported ((Q.cellEnergy hc).Kloc a) (s+1) := by
    refine HL_mono ?_ ((Q.cellEnergy hc).Kfun_mem ha)
    intro x hx
    simp only [Iv,Set.mem_setOf_eq] at hx ⊢
    push_cast at hx ⊢
    omega
  rw [← place_box g hK (n := n) (by omega),flow_sites Q hc ha (by omega),← map_smul]
  have h₁ (j : ℕ) (hj : j ∈ c.support) : g.form.embed (chargeVector Q m j a) =
      place g n (chargeAction Q j (boxSites a n)) := by
    have hw := width_le.mp (Nat.le_of_succ_le hc) j hj
    have hw' : j + 2 ≤ width c := width_le.mp le_rfl j hj
    rw [← charge_sites Q (by omega) ha (by omega),
      place_box g (charge_supported Q ha j) (by omega)]
  rw [Finset.sum_congr rfl fun j hj => by rw [h₁ j hj,← map_smul],← map_sum]
  congr 1
  rw [Q.flow_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold chargeAction
  rw [← Complex.coe_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,smul_comm]

end Time

end Kpz.ThermalPressure.Origin
