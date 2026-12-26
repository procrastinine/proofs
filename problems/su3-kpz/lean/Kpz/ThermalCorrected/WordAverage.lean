import Kpz.ThermalCorrected.WordWave
import Kpz.ThermalCorrected.RowErasure
import Kpz.ThermalCorrected.EndView
import Kpz.ThermalCorrected.FieldTransfer

/-!
# The average over the words as an average of rows

The words of registers, with local terms at the two ends of the chain that conserve the total charge, form an average of rows in the sense of the general transport bound.
-/

noncomputable section
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

section Support
variable {d n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

theorem left_ball {v : ℕ} {X : Joint α d (n+1)} (hX : OnSites (between (n+1) 0 v) X) : InBall (endSite false n) v X := fun j hj => hX j fun hh => by
  rw [mem_between] at hh
  change v < ((j.val:ℤ)-((endSite false n).val:ℤ)).natAbs at hj
  have : (endSite false n).val = 0 := rfl
  omega

theorem right_ball {v : ℕ} {X : Joint α d (n+1)} (hX : OnSites (between (n+1) (n+1-v) (n+1)) X) : InBall (endSite true n) v X := fun j hj => hX j fun hh => by
  rw [mem_between] at hh
  change v < ((j.val:ℤ)-((endSite true n).val:ℤ)).natAbs at hj
  have : (endSite true n).val = n := rfl
  omega

end Support

variable {d : ℕ} [NeZero d] {η : Bond d} {S : Cartesian (One d)} {β : ℝ} {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {e : ℕ} {γ : ℝ} {P : RegisterRows R d e γ}

omit [Nonempty Ω] in
/-- The current of the third spin component at the chosen cuts. -/
theorem index_flow {n : ℕ} (i : ℕ → Fin (edges n)) (x : ℕ) : indexOp Ω (density η (S 2)) i x = siteHom Ω (Cfg d (edges n+1)) (flow η S (edges n+1) (i x).val 2) := by
  rw [indexOp,Kpz.Yangian.place_apply,density_eq]
  rfl

theorem word_ends_exist {n : ℕ} {τ : ι → ℝ} {μ : ℝ} {E : RegisterEnds P η (edges n) τ μ} {ξ : Bond d} {ν C : ℝ} {field : Option (One d)}
    (hstat : StaticChoice η (S 2) μ ξ β ν field) (hC : 1 ≤ C) (hcompare : Compares η ξ β field C)
    (hfield : ∀ ψ, field = some ψ → E.Conserves ψ (fun _ => 0))
    (H : E.Conserves (S 2) (registerSpin R)) (hS : (S 2)ᴴ = S 2) (V : Network HalfSpin.rows) {L : List (List ι)}
    (hL : L.flatten.Nodup) (hne : ∀ T ∈ L, T ≠ []) {h r N : ℕ} {δ : ℝ} (hb : ∀ T : List ι, T.Nodup → (∀ i ∈ T, i ∈ L.flatten) → P.load T ≤ 1 ∧
      RegisterEnds.stateError (η:=η) (P:=P) (n:=edges n) (τ:=τ) (μ:=μ) h T ≤ δ ∧ 0 ≤ (T.map τ).sum ∧ (T.map τ).sum ≤ δ)
    (hsort : ∀ w : Word L, ‖auxHom Ω (Cfg d (edges n+1)) (R.arrange V L w)*E.incoming L.flatten-E.incoming (Word.rest L w++Word.moved L w)*auxHom Ω (Cfg d (edges n+1)) (R.arrange V L w)‖ ≤ δ)
    (he : 1 ≤ e) (hv : (h+2)*e ≤ n) (hLe : L.flatten.length*e ≤ edges n+1) (hN : edges n+1 ≤ 8*N) {i : ℕ → Fin (edges n)} (hi : CentralBlock i N (r+(h+1)*e))
    (hcharge : ∀ w : Word L, ‖totalCharge R (Word.rest L w)‖ ≤ 6*N) (hδ : 5*δ*(N:ℝ)^4 ≤ 1) {a₁ a₂ : ℝ}
    (hspin : ∀ X₀ : Joint Ω d (edges n+1), X₀ᴴ = X₀ → ‖X₀-initialTerm field (E.incoming L.flatten)‖ ≤ δ → ∀ (w : Word L) (k : ℝ),
      thermalNorm (siteHom _ _ (bondEnergy ξ univ)+X₀) β (plane k N (fun a => auxHom Ω (Cfg d (edges n+1)) (totalCharge R L.flatten)+siteHom Ω _ (leftWave (S 2) (i a)))-
        turnBy (carry P V (edges n) L w)ᴴ (plane k N fun a => auxHom Ω (Cfg d (edges n+1)) (totalCharge R (Word.rest L w))+siteHom Ω _ (leftWave (S 2) (i a)))) ≤ a₁)
    (hcur : ∀ X₀ : Joint Ω d (edges n+1), X₀ᴴ = X₀ → ‖X₀-initialTerm field (E.incoming L.flatten)‖ ≤ δ → ∀ W : Word L → Joint Ω d (edges n+1), (∀ w, OnSites (endsSites (edges n) ((h+1)*e)) (W w)) → (∀ w, ‖W w‖ ≤ 2*RegisterEnds.endSize ν) →
      ∀ k : ℝ, thermalNorm (siteHom _ _ (bondEnergy ξ univ)+X₀) β (∑ w, ((Word.weight L w : ℝ):ℂ)•turnBy (carry P V (edges n) L w)ᴴ (imagAverage (cutEnergy ξ Ω (W w)) β
        (plane k N fun x => siteHom Ω (Cfg d (edges n+1)) (flow η S (edges n+1) (i x).val 2)))) ≤ a₂) :
    ∃ A : RowAverage η (S 2) (2*RegisterEnds.endSize μ+↑(2*((h+1)*e))*‖η.h‖) ((h+1)*e) r N,
      (∀ k, StateView η (S 2) (2*RegisterEnds.endSize μ+↑(2*((h+1)*e))*‖η.h‖)
        r N k A.incoming (equilibrium η field A.X) (A.wave k) field) ∧
      (∀ j k, thermalNorm (equilibrium η field A.X) β (A.spin j k) ≤ C*a₁) ∧
      ∀ k, thermalNorm (equilibrium η field A.X) β (A.retained (physicalBeta field β) k) ≤ C*a₂ := by
  let v := (h+1)*e
  have h₆ : 6 ≤ 2*RegisterEnds.endSize μ := by
    rw [RegisterEnds.endSize]
    linarith [E.size_nonneg]
  have hv' : v ≤ n := le_trans (Nat.mul_le_mul_right e (by omega)) hv
  have hen : n ≤ edges n := by unfold edges; omega
  have hs (j : ι) : (registerSpin R j)ᴴ = registerSpin R j := Kpz.Yangian.Corrected.Symmetric.spin_hermitian _ 2
  have hrest (w : Word L) : (Word.rest L w).Nodup ∧ (Word.moved L w).Nodup := by
    obtain ⟨h₁,h₂,-⟩ := List.nodup_append.mp (Word.nodup hL w)
    exact ⟨h₁,h₂⟩
  have hmem (w : Word L) (j : ι) (hj : j ∈ Word.rest L w++Word.moved L w) : j ∈ L.flatten := (Word.perm (L:=L) w).mem_iff.mp hj
  obtain ⟨d₁,d₂,d₄,d₅⟩ := hb L.flatten hL fun _ hj => hj
  obtain ⟨X,x₁,x₂,x₃,x₄,x₅,x₆⟩ := H.left_stationary hstat hfield hS hs hL h d₁ (by omega) d₄
  have hY (w : Word L) := H.left_local hS hs (hrest w).1 h (hb _ (hrest w).1 fun j hj => hmem w j (List.mem_append_left _ hj)).1 (by omega)
    (hb _ (hrest w).1 fun j hj => hmem w j (List.mem_append_left _ hj)).2.2.1
  have hZ (w : Word L) := E.right_local (hrest w).2 h (hb _ (hrest w).2 fun j hj => hmem w j (List.mem_append_right _ hj)).1 he (by omega)
    (hb _ (hrest w).2 fun j hj => hmem w j (List.mem_append_right _ hj)).2.2.1
  choose Y y₁ y₂ y₃ y₄ y₅ using hY
  choose Z z₁ z₂ z₃ z₄ z₅ using hZ
  have hcut (a : ℕ) (ha : a < N) : v < (i a).val ∧ (i a).val+v+1 < edges n := by
    have := hi.inside a ha
    unfold Inside at this
    change v < _ ∧ _
    omega
  have hU (w : Word L) : carry P V (edges n) L w*(carry P V (edges n) L w)ᴴ = 1 ∧ (carry P V (edges n) L w)ᴴ*carry P V (edges n) L w = 1 := ⟨mul_eq_one_comm.mp (carry_unit P V (edges n) hL w),carry_unit P V (edges n) hL w⟩
  let U (w : Word L) : unitary (Joint Ω d (edges n+1)) := ⟨carry P V (edges n) L w,Unitary.mem_iff.mpr ⟨(hU w).2,(hU w).1⟩⟩
  have hW (w : Word L) : OnSites (endsSites (edges n) v) (Y w+Z w) := by
    refine ((y₂ w).mono ?_).add ((z₂ w).mono ?_)
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hW' (w : Word L) : ‖Y w+Z w‖ ≤ 2*RegisterEnds.endSize μ := (norm_add_le _ _).trans (by linarith [y₃ w,z₃ w])
  have hD : 0 ≤ (L.flatten.map τ).sum := d₄
  have hdis (w : Word L) : totalCharge R (Word.rest L w) ∈ R.commutant (Word.moved L w) := by
    obtain ⟨-,-,hd⟩ := List.nodup_append.mp (Word.nodup hL w)
    exact RegisterEnds.listCharge_commutant fun j hj hh => hd j hj j hh rfl
  let A : RowAverage η (S 2) (2*RegisterEnds.endSize μ+↑(2*v)*‖η.h‖) v r N :=
    { α := Ω
      I := Word L
      n := n
      i := i
      p := Word.weight L
      T := totalCharge R L.flatten
      X := X
      L := fun w => totalCharge R (Word.rest L w)
      Y := Y
      Z := Z
      U := U
      size := hN
      center := ⟨fun a ha => by have := hi.inside a ha; unfold Inside at this ⊢; omega,hi.step⟩
      input := fun k => View.of_end (b:=false) hi hv' x₁ (left_ball (x₂.mono (by intro j hj; rw [mem_between] at hj ⊢; omega))) (x₃.trans (by linarith)) k
      left := compatible.incoming x₅ fun a ha y hy => outside_loc x₂ (by rw [mem_between]; have := hcut a ha; omega) _
      right := fun w => by
        have k₁ : compatible (Y w) (S 2) (totalCharge R (Word.rest L w)) i N := compatible.incoming (y₅ w) fun a ha y hy => outside_loc (y₂ w) (by rw [mem_between]; have := hcut a ha; omega) _
        have k₂ : compatible (Z w) (S 2) 0 i N := compatible.outgoing fun a ha y hy => outside_loc (z₂ w) (by rw [mem_between]; have := hcut a ha; omega) _
        intro a ha
        have k₃ := k₂ a ha
        rw [partialSpin,map_zero,zero_add] at k₃
        exact (k₁ a ha).add_left ((z₅ w _ (hdis w)).add_right k₃)
      normalized := Word.weight_sum L hne
      positive := Word.weight_nonneg L
      small := fun w => (hcharge w).trans (mul_le_mul_of_nonneg_right (h₆.trans (le_add_of_nonneg_right (by positivity))) (Nat.cast_nonneg _))
      length := hv'.trans hen
      start := fun w => left_ball (y₂ w)
      finish := fun w => right_ball (z₂ w)
      norm := fun w => (by linarith [y₃ w,z₃ w] : ‖Y w‖+‖Z w‖ ≤ 2*RegisterEnds.endSize μ).trans (le_add_of_nonneg_right (by positivity))
      herm := fun w => by rw [conjTranspose_add,y₁,z₁]
      train := fun w => by
        have hm := hb _ (hrest w).2 fun j hj => hmem w j (List.mem_append_right _ hj)
        have hr := hb _ (hrest w).1 fun j hj => hmem w j (List.mem_append_left _ hj)
        have hle : (Word.moved L w).length*e ≤ edges n+1 := (Nat.mul_le_mul_right e (by rw [← (Word.perm (L:=L) w).length_eq,List.length_append]; exact Nat.le_add_left _ _)).trans hLe
        have k₁ := RegisterEnds.carry_train E hL w (((Nat.le_mul_of_pos_left e (by omega : 0 < h+2)).trans hv).trans (by omega)) hle (hsort w)
        have k₂ := RegisterEnds.train_replace (a:=δ) (b:=2*δ) (X':=X) (O':=Y w+Z w) (norm_isometry (hU w).2) k₁ (x₄.trans d₂) (by
          rw [show Y w+Z w-(E.incoming (Word.rest L w)+E.outgoing (edges n+1) (Word.moved L w)) = (Y w-E.incoming (Word.rest L w))+(Z w-E.outgoing (edges n+1) (Word.moved L w)) by abel]
          exact (norm_add_le _ _).trans (by linarith [(y₄ w).trans hr.2.1,(z₄ w).trans hm.2.1]))
        rw [RegisterEnds.free_energy]
        refine (mul_le_mul_of_nonneg_right (k₂.trans (by linarith [hm.2.2.2] : _ ≤ 5*δ)) (by positivity)).trans hδ }
  have xv := initial_near field x₁ (x₄.trans d₂)
  have hc₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨A,fun k => ?_,fun w k => ?_,fun k => ?_⟩
  · exact hstat.view (A.input k)
      (left_ball (x₂.mono (by intro j hj; rw [mem_between] at hj ⊢; omega))) x₁ (x₃.trans (le_trans (by linarith : _ ≤ 2*RegisterEnds.endSize μ) (le_add_of_nonneg_right (by positivity)))) hi x₆
  · have k₁ := hspin _ xv.1 xv.2 w k
    have k₂ : A.spin w k = plane k N (fun a => auxHom Ω (Cfg d (edges n+1)) (totalCharge R L.flatten)+siteHom Ω _ (leftWave (S 2) (i a)))-
        turnBy (carry P V (edges n) L w)ᴴ (plane k N fun a => auxHom Ω (Cfg d (edges n+1)) (totalCharge R (Word.rest L w))+siteHom Ω _ (leftWave (S 2) (i a))) := by
      change FiniteRow.carried (U w) _ _ = _
      rw [FiniteRow.carried,conjugate_turn]
      rfl
    rw [k₂]
    exact (hcompare X _).trans (mul_le_mul_of_nonneg_left k₁ hc₀)
  · have h₀ : 1 ≤ v := Nat.mul_pos (Nat.succ_pos h) he
    have hterm (w : Word L) := hstat.terminal h₀ (hW w) (hW' w)
    have k₁ := hcur _ xv.1 xv.2 (fun w => terminalTerm field (Y w+Z w)) (fun w => (hterm w).1) (fun w => (hterm w).2) k
    have k₂ : A.retained (physicalBeta field β) k = ∑ w, ((Word.weight L w : ℝ):ℂ)•turnBy (carry P V (edges n) L w)ᴴ (imagAverage (cutEnergy ξ Ω (terminalTerm field (Y w+Z w))) β
        (plane k N fun x => siteHom Ω (Cfg d (edges n+1)) (flow η S (edges n+1) (i x).val 2))) := by
      change ∑ w, ((Word.weight L w : ℝ):ℂ)•Window.conjugate (U w)⁻¹ (imagAverage (free η Ω (edges n)+(Y w+Z w)) (physicalBeta field β) (plane k N (indexOp Ω (density η (S 2)) i))) = _
      refine sum_congr rfl fun w _ => ?_
      rw [conjugate_turn,hstat.average,show indexOp Ω (density η (S 2)) i = fun x => siteHom Ω (Cfg d (edges n+1)) (flow η S (edges n+1) (i x).val 2) from funext fun x => index_flow i x]
    rw [k₂]
    exact (hcompare X _).trans (mul_le_mul_of_nonneg_left k₁ hc₀)

end Kpz.ThermalCorrected
