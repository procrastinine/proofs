import Kpz.ThermalCorrected.WordTrain
import Kpz.ThermalCorrected.RowWaves
import Kpz.ThermalCorrected.ImaginaryShift

/-!
# The spin transported by the rows of a word

The spin transported by several rows is a sum of the spins transported by single rows, each of them moved by the rows that act before it. In the state of all registers every
summand has nearly the same size as in the state of its own row, because the states differ only near the two ends of the chain.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker Nat
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

section Ends

/-- The bonds near the two ends of a chain. -/
theorem ends_growth (n m : ℕ) : Growth (fun j => univ.filter fun b : Fin n => b.val < m+j ∨ n < b.val+1+(m+j)) (between (n+1) 0 m ∪ between (n+1) (n+1-m) (n+1)) 2 where
  near j b hb b' h₁ h₂ := by
    simp only [mem_filter,mem_univ,true_and] at *
    omega
  touch b hb := by
    simp only [mem_filter,mem_univ,true_and,mem_union,mem_between,Fin.val_castSucc,Fin.val_succ] at *
    omega
  card j := by
    have h₁ : ((univ.filter fun b : Fin n => b.val < m+(j+1) ∨ n < b.val+1+(m+(j+1))) \ univ.filter fun b : Fin n => b.val < m+j ∨ n < b.val+1+(m+j)) ⊆
        univ.filter fun b : Fin n => b.val = m+j ∨ b.val = n-1-(m+j) := by
      intro b hb
      simp only [mem_sdiff,mem_filter,mem_univ,true_and] at *
      omega
    refine (card_le_card h₁).trans ?_
    rw [filter_or]
    refine (card_union_le _ _).trans ?_
    have h₂ (v : ℕ) : (univ.filter fun b : Fin n => b.val = v).card ≤ 1 := card_le_one.mpr fun a ha b hb => Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    exact add_le_add (h₂ _) (h₂ _)
  full := ⟨n,filter_true_of_mem fun b _ => .inl (by have := b.isLt; omega)⟩

/-- Bounded terms near the two ends change the thermal norm by a constant factor only. -/
theorem ends_change {d : ℕ} [NeZero d] (η : Bond d) (β B : ℝ) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {X Y : Joint α d (n+1)},
    OnSites (between (n+1) 0 m ∪ between (n+1) (n+1-m) (n+1)) X → OnSites (between (n+1) 0 m ∪ between (n+1) (n+1-m) (n+1)) Y → ‖X‖ ≤ B → ‖Y‖ ≤ B → Xᴴ = X → Yᴴ = Y →
      ∀ Z, thermalNorm (siteHom α _ (bondEnergy η univ)+X) β Z ≤ c*thermalNorm (siteHom α _ (bondEnergy η univ)+Y) β Z := by
  obtain ⟨c,hc,h⟩ := ratio_compare η β B (2*m) 2 one_lt_two
  refine ⟨c,hc,fun {n α} _ _ _ {X Y} hX hY hXB hYB hXh hYh => (h (ends_growth n m) ?_ hX hY hXB hYB hXh hYh).1⟩
  have h₁ : (univ.filter fun b : Fin n => b.val < m+0 ∨ n < b.val+1+(m+0)) ⊆ (univ.filter fun b : Fin n => b.val < m) ∪ univ.filter fun b : Fin n => n-m ≤ b.val := by
    intro b hb
    simp only [mem_union,mem_filter,mem_univ,true_and] at *
    omega
  refine (card_le_card h₁).trans ((card_union_le _ _).trans ?_)
  have h₂ : (univ.filter fun b : Fin n => b.val < m).card ≤ m := by
    refine (card_le_card_of_injOn (fun b : Fin n => b.val) (t:=range m) (fun b hb => mem_coe.mpr (mem_range.mpr (mem_filter.mp hb).2)) fun a _ b _ h => Fin.ext h).trans_eq (card_range m)
  have h₃ : (univ.filter fun b : Fin n => n-m ≤ b.val).card ≤ m := by
    refine (card_le_card_of_injOn (fun b : Fin n => n-1-b.val) (t:=range m) (fun b hb => mem_coe.mpr (mem_range.mpr (by have h₄ : n-m ≤ b.val := (mem_filter.mp hb).2; have := b.isLt; show n-1-b.val < m; omega))) fun a _ b _ h => Fin.ext (by
      have h' : n-1-a.val = n-1-b.val := h
      have := a.isLt
      have := b.isLt
      omega)).trans_eq (card_range m)
  omega

end Ends

variable {d : ℕ} [NeZero d] {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι} {e n : ℕ} {c : ℝ} {P : RegisterRows R d e c} {η : Bond d} {τ : ι → ℝ}

/-- A bound for the terms of a sum of moved operators gives a bound for the sum. -/
theorem markSum_thermal [Nonempty Ω] {x F : ι → Joint Ω d n} {K W : Joint Ω d n} (hK : Kᴴ = K) {β : ℝ} {b : ι → ℝ} {L : List ι}
    (h : ∀ i L', i::L' <:+ L → thermalNorm K β (turnBy (rowProduct x L'*W)ᴴ (F i)) ≤ b i) : thermalNorm K β (turnBy Wᴴ (markSum x F L)) ≤ (L.map b).sum := by
  induction L with
  | nil => simp [markSum,turnBy,thermalNorm]
  | cons i L ih =>
    rw [markSum,turnBy_add,turnBy_comp,← conjTranspose_mul,List.map_cons,List.sum_cons,add_comm (b i)]
    exact (thermalNorm_add K β _ _ hK).trans (add_le_add (ih fun j L' h' => h j L' (h'.trans (List.suffix_cons i L))) (h i L List.suffix_rfl))

/-- The spin at a cut that the rows of a list transport. -/
def listSpin (P : RegisterRows R d e c) (q : One d) (s : ∀ i, Mat (SymIdx 2 (R.size i))) (Q : Joint Ω d (n+1)) (L : List ι) : Joint Ω d (n+1) :=
  auxHom Ω (Cfg d (n+1)) (RegisterEnds.listCharge R s L)+Q-turnBy (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))ᴴ Q

/-- The transported spin of a list is a sum over the registers. -/
theorem listSpin_marks (q : One d) (s : ∀ i, Mat (SymIdx 2 (R.size i))) (Q : Joint Ω d (n+1)) {L : List ι} (hL : L.Nodup) :
    listSpin P q s Q L = markSum (liftedRow P 0 (n+1)) (fun i => auxHom Ω (Cfg d (n+1)) (R.put i (s i))+Q-turnBy (liftedRow P 0 (n+1) i)ᴴ Q) L := by
  induction L with
  | nil =>
    change auxHom Ω (Cfg d (n+1)) 0+Q-turnBy (1 : Joint Ω d (n+1))ᴴ Q = 0
    rw [conjTranspose_one,turn_one,map_zero,zero_add,sub_self]
  | cons i L ih =>
    obtain ⟨hi,hL'⟩ := List.nodup_cons.mp hL
    let U : Joint Ω d (n+1) := rowProduct (liftedRow P 0 (n+1)) L
    have hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1 := by
      have := RegisterEnds.list_unit (P:=P) (n:=n) L 0 (n+1)
      rwa [list_rows] at this
    have h₁ : Commute U (auxHom Ω (Cfg d (n+1)) (R.put i (s i))) :=
      (lifted_separate P 0 (n+1)).outside fun j hj => lifted_commutant P 0 (n+1) j (R.put_commutant (by simpa using fun e : i = j => hi (e ▸ hj)) (s i))
    have h₂ : turnBy Uᴴ (auxHom Ω (Cfg d (n+1)) (R.put i (s i))) = auxHom Ω (Cfg d (n+1)) (R.put i (s i)) := by
      rw [turnBy,conjTranspose_conjTranspose,Matrix.mul_assoc,← h₁.eq,← Matrix.mul_assoc,hU.2,Matrix.one_mul]
    have hs (V X Y : Joint Ω d (n+1)) : turnBy V (X-Y) = turnBy V X-turnBy V Y := by simp only [turnBy,Matrix.mul_sub,Matrix.sub_mul]
    rw [markSum,← ih hL',hs,turnBy_add,h₂,turnBy_comp,← conjTranspose_mul]
    have e₁ : (P.list (n+1) (i::L) 0 (n+1) : Joint Ω d (n+1)) = liftedRow P 0 (n+1) i*U := by rw [list_rows,rowProduct,List.map_cons,List.prod_cons]; rfl
    have e₂ : (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1)) = U := list_rows P L 0 (n+1)
    have e₃ : RegisterEnds.listCharge R s (i::L) = R.put i (s i)+RegisterEnds.listCharge R s L := rfl
    rw [listSpin,listSpin,e₁,e₂,e₃,map_add]
    abel

variable (η) in
/-- The spins that the rows of some registers transport are bounded in the state of all registers by the bounds in the states of single registers. -/
theorem split_thermal {μ : ℝ} (hμ : 0 ≤ μ) (β : ℝ) (h e : ℕ) : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {n : ℕ} {c : ℝ} {P : RegisterRows R d e c} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ)
    {D Rr M : List ι}, D.Nodup → (Rr++M).Perm D → 1 ≤ e → (h+2)*e ≤ n+1 → M.length*e ≤ n+1 → ∀ {δ : ℝ},
      (∀ L : List ι, L.Nodup → (∀ i ∈ L, i ∈ D) → P.load L ≤ 1 ∧ RegisterEnds.stateError (η:=η) (P:=P) (n:=n) (τ:=τ) (μ:=μ) h L ≤ δ ∧ 0 ≤ (L.map τ).sum ∧ (L.map τ).sum ≤ δ) →
      (∀ i ∈ M, c ≤ R.size i) → ∀ {W : Mat Ω}, Wᴴ*W = 1 → ‖auxHom Ω (Cfg d (n+1)) W*E.incoming D-E.incoming (Rr++M)*auxHom Ω (Cfg d (n+1)) W‖ ≤ δ → ∀ {X₀ : Joint Ω d (n+1)}, X₀ᴴ = X₀ → ‖X₀-E.incoming D‖ ≤ δ →
      ∀ {f : ∀ i, Joint (SymIdx 2 (R.size i)) d (n+1)} {σ : ι → ℝ} {B : ℝ}, (∀ i ∈ M, ‖f i‖ ≤ B) → 2*|β| *(5*δ)*B^2 ≤ 1 →
      (∀ i ∈ M, thermalNorm (siteHom _ _ (bondEnergy η univ)+E.enter i) β (f i) ≤ σ i) →
        thermalNorm (siteHom _ _ (bondEnergy η univ)+X₀) β (turnBy (auxHom Ω (Cfg d (n+1)) W)ᴴ (markSum (liftedRow P 0 (n+1)) (fun i => extendStar (Cfg d (n+1)) (R.put i) (f i)) M)) ≤
          (M.map fun i => c₀*σ i+1).sum := by
  obtain ⟨c₀,hc₀,hch⟩ := ends_change η β (2*RegisterEnds.endSize μ) ((h+1)*e)
  refine ⟨c₀,hc₀,fun {Ω ι} _ _ _ {R n c P τ} E {D Rr M} hD hperm he hn hMn {δ} hb hsize {W} hW hδ {X₀} hX₀ hX₀' {f σ B} hf hB hσ => ?_⟩
  have hnd : (Rr++M).Nodup := hperm.nodup_iff.mpr hD
  have hherm {Z : Joint Ω d (n+1)} (hZ : Zᴴ = Z) : (siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+Z)ᴴ = siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+Z := cutEnergy_herm η hZ
  refine markSum_thermal (hherm hX₀) fun i L' hL' => ?_
  obtain ⟨A,hA⟩ := hL'
  have hiM : i ∈ M := hA ▸ List.mem_append_right _ List.mem_cons_self
  let N := Rr++(A++[i])
  have e₀ : Rr++M = N++L' := by rw [← hA]; simp only [N,List.append_assoc,List.singleton_append]
  rw [e₀] at hδ hnd hperm
  obtain ⟨hN,hL'nd,-⟩ := List.nodup_append.mp hnd
  have hNs (j : ι) (hj : j ∈ N) : j ∈ D := hperm.mem_iff.mp (List.mem_append_left _ hj)
  have hLs (j : ι) (hj : j ∈ L') : j ∈ D := hperm.mem_iff.mp (List.mem_append_right _ hj)
  obtain ⟨n₁,n₂,n₄,n₅⟩ := hb N hN hNs
  obtain ⟨l₁,l₂,l₄,l₅⟩ := hb L' hL'nd hLs
  have hen : e ≤ (h+1)*e := Nat.le_mul_of_pos_left e (Nat.succ_pos _)
  have hen' : (h+2)*e = (h+1)*e+e := by ring
  obtain ⟨X₁,hX₁⟩ := E.left_state hN h n₁ hn n₄
  obtain ⟨X₂,hX₂h,hX₂s,hX₂n,hX₂d,-⟩ := E.right_local hL'nd h l₁ he hn l₄
  have hX₁d : ‖X₁-E.incoming N‖ ≤ δ := by
    refine le_trans (le_of_eq ?_) (hX₁.near.trans n₂)
    have e₁ : turnBy (sideRow (P.short h n N) true) (E.energy N)-cutEnergy η Ω X₁ = -(X₁-E.incoming N) := by
      change turnBy (1 : Joint Ω d (n+1)) (E.energy N)-_ = _
      rw [turn_one,RegisterEnds.energy,cutEnergy]
      abel
    rw [e₁,norm_neg]
  have hlen : L'.length*e ≤ n+1 := by
    refine le_trans (Nat.mul_le_mul_right e ?_) hMn
    rw [← hA,List.length_append,List.length_cons]
    omega
  have htr := E.split_train hW hL'nd (by omega) hlen hδ
  have hU : (rowProduct (liftedRow P 0 (n+1)) L'*auxHom Ω (Cfg d (n+1)) W)ᴴ*(rowProduct (liftedRow P 0 (n+1)) L'*auxHom Ω (Cfg d (n+1)) W) = 1 := by
    have k₁ := (lifted_separate (n:=n+1) P 0 (n+1)).product_unit L'
    rw [conjTranspose_mul]
    calc _ = (auxHom Ω (Cfg d (n+1)) W)ᴴ*((rowProduct (liftedRow P 0 (n+1)) L')ᴴ*rowProduct (liftedRow P 0 (n+1)) L')*auxHom Ω (Cfg d (n+1)) W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [k₁,Matrix.mul_one,conjTranspose_auxHom,← map_mul,hW,map_one]
  let U : unitary (Joint Ω d (n+1)) := ⟨rowProduct (liftedRow P 0 (n+1)) L'*auxHom Ω (Cfg d (n+1)) W,Unitary.mem_iff.mpr ⟨hU,mul_eq_one_comm.mp hU⟩⟩
  have hU₁ : ‖rowProduct (liftedRow P 0 (n+1)) L'*auxHom Ω (Cfg d (n+1)) W‖ ≤ 1 := norm_isometry hU
  rw [list_rows] at htr
  have hO : ‖(X₁+X₂)-(E.incoming N+E.outgoing (n+1) L')‖ ≤ 2*δ := by
    have k₁ : (X₁+X₂)-(E.incoming N+E.outgoing (n+1) L') = (X₁-E.incoming N)+(X₂-E.outgoing (n+1) L') := by abel
    rw [k₁]
    exact (norm_add_le _ _).trans (by linarith)
  have htr' := RegisterEnds.train_replace hU₁ htr hX₀' hO
  have hF : ‖extendStar (Cfg d (n+1)) (R.put i) (f i)‖ ≤ B := (RegisterEnds.lift_norm i _).trans (hf i hiM)
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hδ
  have k₂ := thermal_shift (β:=β) (hherm hX₀) (hherm (Z:=X₁+X₂) (by rw [conjTranspose_add,hX₁.term,hX₂h])) U (extendStar (Cfg d (n+1)) (R.put i) (f i)) (by
    refine le_trans ?_ hB
    have k₃ : ‖(U : Joint Ω d (n+1))*(siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+X₀)-(siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+(X₁+X₂))*U‖ ≤ 5*δ := htr'.trans (by linarith)
    gcongr)
  refine LE.le.trans k₂ (add_le_add ?_ le_rfl)
  have hEn : OnSites (between (n+1) 0 ((h+1)*e) ∪ between (n+1) (n+1-(h+1)*e) (n+1)) (extendStar (Cfg d (n+1)) (R.put i) (E.enter i)) :=
    ((E.enter_sites i).extend (R.put i)).mono ((between_mono le_rfl hen).trans subset_union_left)
  have hEh : (extendStar (Cfg d (n+1)) (R.put i) (E.enter i))ᴴ = extendStar (Cfg d (n+1)) (R.put i) (E.enter i) := by rw [RegisterEnds.lift_star,E.enter_herm]
  have hEb : ‖extendStar (Cfg d (n+1)) (R.put i) (E.enter i)‖ ≤ 2*RegisterEnds.endSize μ := by
    refine (RegisterEnds.lift_norm i _).trans ((E.enter_norm i).trans ?_)
    have : c/R.size i ≤ 1 := div_le_one_of_le₀ (hsize i hiM) (Nat.cast_nonneg _)
    rw [RegisterEnds.endSize]
    linarith
  refine (hch ((hX₁.sites.mono subset_union_left).add (hX₂s.mono subset_union_right)) hEn ((norm_add_le _ _).trans (by linarith [hX₁.norm])) hEb (by rw [conjTranspose_add,hX₁.term,hX₂h]) hEh _).trans ?_
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hσ i hiM)) (by linarith)
  have k₄ : siteHom Ω (Cfg d (n+1)) (bondEnergy η univ)+extendStar (Cfg d (n+1)) (R.put i) (E.enter i) = extendStar (Cfg d (n+1)) (R.put i) (siteHom _ _ (bondEnergy η univ)+E.enter i) := by
    rw [map_add,extendStar_site]
  rw [k₄,thermalNorm,thermalNorm,RegisterEnds.lift_star,← map_mul]
  congr 2
  exact gibbs_hom (extendStar (Cfg d (n+1)) (R.put i)).toAlgHom _ _ _

end Kpz.ThermalCorrected
