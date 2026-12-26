import Kpz.ThermalCorrected.RegisterWave

/-!
# The charge of a word of registers

The matrices that sort the registers conserve their total spin. The spin that a word of the average transports is therefore, after a rotation of the registers, the sum over the
moved registers of the spins that their single rows transport.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A matrix of two registers that conserves the sum of two operators, inserted into a larger space. -/
theorem insertPair_total {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] (f : Emb α γ) (g : Emb β γ)
    (hc : ∀ X Y, Commute (f X) (g Y)) {M : PairM α β} {X : Mat α} {Y : Mat β} (h : Commute M (auxHom α β X+siteHom α β Y)) : Commute (insertPair f g M) (f X+g Y) := by
  have h₁ := h.map (productStar f g hc)
  rwa [productStar_apply,map_add,productStar_aux,productStar_site] at h₁

section Registers
variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι) (V : Network HalfSpin.rows)

/-- One component of the spin of a register. -/
def registerSpin (i : ι) : Mat (SymIdx 2 (R.size i)) := Symmetric.spin (R.size i) 2

theorem link_pair {i j : ι} (hij : i ≠ j) : Commute (V.link (R.slot i) (R.slot j)) (R.put i (registerSpin R i)+R.put j (registerSpin R j)) := by
  have h₀ := insertPair_total (R.slot i).put (R.slot j).put (R.apart i j hij) (HalfSpin.rows.link_total V.u (R.size i) (R.size j) 2)
  have h₁ (k : ι) : (R.slot k).put ((HalfSpin.rows.register (R.size k)).T 2) = (Real.sqrt 2:ℂ)•R.put k (registerSpin R k) := by
    rw [← map_smul]
    exact congrArg (R.put k) (HalfSpin.register_letter _ 2)
  have h₂ : Commute (V.link (R.slot i) (R.slot j)) ((Real.sqrt 2:ℂ)•(R.put i (registerSpin R i)+R.put j (registerSpin R j))) := by
    rw [smul_add]
    exact (congrArg (Commute (V.link (R.slot i) (R.slot j))) (congrArg₂ (·+·) (h₁ i) (h₁ j))).mp h₀
  have h₃ := h₂.smul_right (Real.sqrt 2:ℂ)⁻¹
  rwa [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr HalfSpin.two_ne)] at h₃

/-- The total charge of the registers of a list. -/
def totalCharge (L : List ι) : Mat Ω := RegisterEnds.listCharge R (registerSpin R) L

theorem totalCharge_perm {L L' : List ι} (h : L.Perm L') : totalCharge R L = totalCharge R L' := (h.map _).sum_eq

theorem totalCharge_append (L L' : List ι) : totalCharge R (L++L') = totalCharge R L+totalCharge R L' := by
  rw [totalCharge,RegisterEnds.listCharge,List.map_append,List.sum_append]
  rfl

theorem link_charge {i j : ι} {D : List ι} (hD : D.Nodup) (hi : i ∈ D) (hj : j ∈ D) (hij : i ≠ j) : Commute (V.link (R.slot i) (R.slot j)) (totalCharge R D) := by
  classical
  have h₁ : D.Perm (i::j::(D.erase i).erase j) :=
    (List.perm_cons_erase hi).trans ((List.perm_cons_erase ((List.mem_erase_of_ne hij.symm).mpr hj)).cons i)
  have h₂ := h₁.nodup_iff.mp hD
  obtain ⟨hi',h₃⟩ := List.nodup_cons.mp h₂
  obtain ⟨hj',-⟩ := List.nodup_cons.mp h₃
  rw [totalCharge_perm R h₁]
  change Commute _ (R.put i (registerSpin R i)+(R.put j (registerSpin R j)+totalCharge R ((D.erase i).erase j)))
  rw [← add_assoc]
  refine (link_pair R V hij).add_right ?_
  refine Commute.list_sum_right _ _ fun F hF => ?_
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hF
  exact insertPair_commutes _ _ _ _ (fun X => R.apart i l (fun hh => hi' (List.mem_cons_of_mem _ (hh ▸ hl))) X _) fun X => R.apart j l (fun hh => hj' (hh ▸ hl)) X _

/-- The matrices that sort the registers conserve their total charge. -/
theorem sort_charge {A B D : List ι} (hD : D.Nodup) (hA : ∀ i ∈ A, i ∈ D) (hB : ∀ i ∈ B, i ∈ D) (h : ∀ i ∈ B, i ∉ A) : Commute (R.sort V A B) (totalCharge R D) := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  refine Commute.list_prod_left _ _ fun y hy => ?_
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hj)
  exact link_charge R V hD (hB i hi) (hA l hl) fun hh => h i hi (hh ▸ hl)

theorem arrange_charge {L : List (List ι)} (h : L.flatten.Nodup) (w : Word L) {D : List ι} (hD : D.Nodup) (hL : ∀ i ∈ L.flatten, i ∈ D) :
    Commute (R.arrange V L w) (totalCharge R D) := by
  induction L with
  | nil => exact Commute.one_left _
  | cons T L ih =>
    have h' : (T++L.flatten).Nodup := h
    obtain ⟨-,hA,hTA⟩ := List.nodup_append.mp h'
    have hL' (i : ι) (hi : i ∈ T++L.flatten) : i ∈ D := hL i hi
    refine (ih hA w.2 fun i hi => hL' i (List.mem_append_right _ hi)).mul_left (sort_charge R V hD (fun i hi => hL' i (List.mem_append_right _ hi)) (fun i hi =>
      hL' i (List.mem_append_left _ (List.mem_of_mem_drop hi))) fun i hi hh => hTA i (List.mem_of_mem_drop hi) i hh rfl)

end Registers

section Conserved
open Kpz.ThermalTransport.FiniteRow.SpinMoment
variable {d m : ℕ} [NeZero d] {S : Cartesian (One d)} {η : Bond d} {κ : ℝ} {γ : Type} [Fintype γ] [DecidableEq γ] {P₀ : Pattern S γ} {f : Completion S}
  {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι)

omit [NeZero d] in
theorem spinOn_all (S : Cartesian (One d)) (n : ℕ) (i : Fin 3) : SpinMoment.spinOn S n 0 n i = ∑ j : Fin n, loc j (S i) := by
  rw [SpinMoment.spinOn,← Finset.range_eq_Ico,Finset.sum_range]
  exact sum_congr rfl fun x _ => dite_eq_left x.isLt

/-- The rows and the end terms of the registers of a pattern conserve one component of the spin. -/
theorem pattern_conserves (hη : Isotropic η S) (hB : P₀.Boundary η f κ m) {r : ℕ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) {L e p : ℕ} {b u : ℝ}
    (hR : ∀ i, Ready L ((P₀.tagged κ).size L) b p (R.size i)) (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hs : ∀ i, 4 ≤ R.size i) (hp : 0 < p) (he : 0 < e) (hl : 2*p*r+1 ≤ e)
    (hm : m+1 ≤ e) (hL : 2*e+1 ≤ L) {n : ℕ} (hn : e ≤ n+1) : (patternEnds R hη hB h hw hR hu ha hs hp he hl hm hL n).Conserves (S 2) (registerSpin R) where
  row i := by
    have H := (h.strip hw (hR i) e hu ha (hs i) hp he (by omega) hL (n+1)).total 0 (n+1) (Nat.zero_le _) le_rfl 2
    have e₁ : RegisterEnds.siteSum (SymIdx 2 (R.size i)) d (n+1) (S 2) = siteHom (SymIdx 2 (R.size i)) (Cfg d (n+1)) (SpinMoment.spinOn S (n+1) 0 (n+1) 2) := by rw [RegisterEnds.siteSum,spinOn_all]
    rw [e₁]
    exact H
  enter i := h.enter_spin hw (hR i) hu f hn 2

end Conserved

section Word
variable {d : ℕ} [NeZero d] {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι} {e n : ℕ} {c : ℝ} {P : RegisterRows R d e c} {V : Network HalfSpin.rows}

theorem markSum_plane {m : ℕ} (x : ι → Joint Ω d m) (F : ℕ → ι → Joint Ω d m) (k : ℝ) (N : ℕ) (L : List ι) :
    markSum x (fun i => plane k N fun a => F a i) L = plane k N fun a => markSum x (F a) L := by
  induction L with
  | nil =>
    change (0 : Joint Ω d m) = plane k N fun _ => 0
    simp only [plane,smul_zero,sum_const_zero]
  | cons i L ih =>
    have h₁ (a : ℕ) : turnBy (rowProduct x L)ᴴ (ph k a•F a i) = ph k a•turnBy (rowProduct x L)ᴴ (F a i) := by rw [turnBy,turnBy,Matrix.mul_smul,Matrix.smul_mul]
    rw [markSum,ih]
    simp only [markSum,plane,turnBy_sum,h₁,smul_add,sum_add_distrib]

/-- The spin that a word transports, for one cut. -/
theorem word_listSpin {L : List (List ι)} (hL : L.flatten.Nodup) (w : Word L) (q : Obs d (n+1)) :
    auxHom Ω (Cfg d (n+1)) (totalCharge R L.flatten)+siteHom Ω _ q-turnBy (carry P V n L w)ᴴ (auxHom Ω (Cfg d (n+1)) (totalCharge R (Word.rest L w))+siteHom Ω _ q) =
      turnBy (auxHom Ω (Cfg d (n+1)) (R.arrange V L w))ᴴ (listSpin P (0 : One d) (registerSpin R) (siteHom Ω _ q) (Word.moved L w)) := by
  let Z : Joint Ω d (n+1) := auxHom Ω (Cfg d (n+1)) (R.arrange V L w)
  let U : Joint Ω d (n+1) := P.list (n+1) (Word.moved L w) 0 (n+1)
  let Q : Joint Ω d (n+1) := siteHom Ω _ q
  let K : Joint Ω d (n+1) := auxHom Ω (Cfg d (n+1)) (totalCharge R (Word.rest L w))
  let M : Joint Ω d (n+1) := auxHom Ω (Cfg d (n+1)) (totalCharge R (Word.moved L w))
  have hZ : Zᴴ*Z = 1 := by rw [conjTranspose_auxHom,← map_mul,R.arrange_unit V hL w,map_one]
  have hU : Uᴴ*U = 1 := (RegisterEnds.list_unit (P:=P) (n:=n) (Word.moved L w) 0 (n+1)).2
  have h₁ : auxHom Ω (Cfg d (n+1)) (totalCharge R L.flatten) = K+M := by
    rw [← totalCharge_perm R (Word.perm L w),totalCharge_append,map_add]
  have h₂ : Commute Z (K+M) := by
    rw [← h₁]
    exact (arrange_charge R V hL w hL fun _ hi => hi).map (auxHom Ω (Cfg d (n+1)))
  have h₃ : Commute Z Q := aux_site_comm _ _
  have h₄ : Commute K U := by
    obtain ⟨-,-,hd⟩ := List.nodup_append.mp (Word.nodup hL w)
    have h₅ : totalCharge R (Word.rest L w) ∈ R.commutant (Word.moved L w) := RegisterEnds.listCharge_commutant fun i hi hh => hd i hi i hh rfl
    exact ((P.listRow (n+1) (List.nodup_append.mp (Word.nodup hL w)).2.1).outside 0 (n+1) _ h₅).symm
  have hfix {X : Joint Ω d (n+1)} (h : Commute Z X) : turnBy Zᴴ X = X := by
    rw [turnBy,conjTranspose_conjTranspose,Matrix.mul_assoc,← h.eq,← Matrix.mul_assoc,hZ,Matrix.one_mul]
  have hK : turnBy Uᴴ K = K := by
    rw [turnBy,conjTranspose_conjTranspose,Matrix.mul_assoc,h₄.eq,← Matrix.mul_assoc,hU,Matrix.one_mul]
  rw [h₁]
  change K+M+Q-turnBy (U*Z)ᴴ (K+Q) = turnBy Zᴴ (M+Q-turnBy Uᴴ Q)
  rw [conjTranspose_mul,← turnBy_comp,turnBy_add,hK,turnBy_sub,turnBy_add,turnBy_add,hfix h₃]
  have h₅ := hfix h₂
  rw [turnBy_add] at h₅
  rw [← h₅]
  abel

/-- The spin that one register transports, as a wave over the cuts. -/
def registerWave (P : RegisterRows R d e c) (n : ℕ) (q : ℕ → Obs d (n+1)) (k : ℝ) (N : ℕ) (i : ι) : Joint (SymIdx 2 (R.size i)) d (n+1) :=
  plane k N fun a => auxHom _ (Cfg d (n+1)) (registerSpin R i)+siteHom _ _ (q a)-turnBy (rowMatrix (P.steps i (n+1)) 0 (n+1))ᴴ (siteHom _ _ (q a))

/-- The spin that a word transports is a sum over the moved registers, up to a rotation of the registers. -/
theorem word_spin {L : List (List ι)} (hL : L.flatten.Nodup) (w : Word L) (q : ℕ → Obs d (n+1)) (k : ℝ) (N : ℕ) :
    plane k N (fun a => auxHom Ω (Cfg d (n+1)) (totalCharge R L.flatten)+siteHom Ω _ (q a))-
        turnBy (carry P V n L w)ᴴ (plane k N fun a => auxHom Ω (Cfg d (n+1)) (totalCharge R (Word.rest L w))+siteHom Ω _ (q a)) =
      turnBy (auxHom Ω (Cfg d (n+1)) (R.arrange V L w))ᴴ (markSum (liftedRow P 0 (n+1)) (fun i => extendStar (Cfg d (n+1)) (R.put i) (registerWave P n q k N i)) (Word.moved L w)) := by
  have hs (U : Joint Ω d (n+1)) (F : ℕ → Joint Ω d (n+1)) : turnBy U (plane k N F) = plane k N fun a => turnBy U (F a) := by
    rw [plane,plane,turnBy_sum]
    exact sum_congr rfl fun a _ => by rw [turnBy,turnBy,Matrix.mul_smul,Matrix.smul_mul]
  have hd (F G : ℕ → Joint Ω d (n+1)) : plane k N F-plane k N G = plane k N fun a => F a-G a := by
    simp only [plane,smul_sub,sum_sub_distrib]
  have h₁ (i : ι) : extendStar (Cfg d (n+1)) (R.put i) (registerWave P n q k N i) = plane k N fun a =>
      auxHom Ω (Cfg d (n+1)) (R.put i (registerSpin R i))+siteHom Ω _ (q a)-turnBy (liftedRow P 0 (n+1) i)ᴴ (siteHom Ω _ (q a)) := by
    have e₀ (a : ℕ) : extendStar (Cfg d (n+1)) (R.put i) (turnBy (rowMatrix (P.steps i (n+1)) 0 (n+1))ᴴ (siteHom _ _ (q a))) = turnBy (liftedRow P 0 (n+1) i)ᴴ (siteHom Ω _ (q a)) := by
      rw [turnBy,map_mul,map_mul,extendStar_site,turnBy,conjTranspose_conjTranspose,conjTranspose_conjTranspose,← star_eq_conjTranspose,map_star]
      rfl
    simp only [registerWave,plane,map_sum,map_smul,map_sub,map_add,extendStar_aux,extendStar_site,e₀]
  simp only [h₁]
  rw [markSum_plane,hs,hd,hs]
  refine sum_congr rfl fun a _ => congrArg _ ?_
  dsimp only
  rw [word_listSpin hL w (q a),listSpin_marks (0 : One d) (registerSpin R) _ (List.nodup_append.mp (Word.nodup hL w)).2.1]

end Word

end Kpz.ThermalCorrected
