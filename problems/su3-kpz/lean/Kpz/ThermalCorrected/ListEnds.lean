import Kpz.ThermalCorrected.ListFrames
import Kpz.ThermalCorrected.CutEnergy

/-!
# End terms of a list of registers

The rows of one register move a small term of the energy from the first site to the last site of an interval. The rows of a list
do the same with a sum of such terms, one for each register. The incoming term of a list acts on an interval at the beginning
of the chain. At a cut the outgoing term is a sum of operators whose supports grow to the left while their norms decrease fast.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Yangian.Corrected.Window (Steps Local join quotient)
open scoped Matrix.Norms.L2Operator Kronecker InnerProductSpace Nat
namespace Kpz.ThermalCorrected

variable {d n : ℕ} [NeZero d] {Ω κ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ]

section Terms
variable {x y e : ℕ} {b b' D D' : ℝ} {𝔠 𝔠' : Set (Mat Ω)} {A A' : ℕ → Joint Ω d n}

omit [NeZero d] in
theorem turn_sites {S : Finset (Fin n)} {U Z : Joint Ω d n} (hU : OnSites S U) (hZ : OnSites S Z) : OnSites S (turnBy U Z) :=
  (hU.mul hZ).mul hU.star

omit [NeZero d] in
theorem Terms.mono (h : Terms x y e b D 𝔠 A) {y' : ℕ} (hy : y ≤ y') (hb : b ≤ b') (hb' : 0 ≤ b) (hD : 0 ≤ D) (hD' : D ≤ D') (hc : 𝔠' ⊆ 𝔠) : Terms x y' e b' D' 𝔠' A where
  inside k hk := ⟨(h.inside k hk).1.mono (between_mono le_rfl hy),(h.inside k hk).2.trans (by have := hb'.trans hb; gcongr)⟩
  outside k F hF := h.outside k F (hc hF)

omit [NeZero d] in
theorem Expands.mono {K : ℕ} {Z : Joint Ω d n} (h : Expands A b D K Z) (hb : b ≤ b') (hb' : 0 ≤ b) (hD : 0 ≤ D) (hD' : D ≤ D') : Expands A b' D' K Z :=
  h.trans (by have := hb'.trans hb; gcongr)

omit [NeZero d] in
theorem Terms.add (h : Terms x y e b D 𝔠 A) (h' : Terms x y e b' D 𝔠 A') : Terms x y e (b+b') D 𝔠 (fun k => A k+A' k) where
  inside k hk := ⟨(h.inside k hk).1.add (h'.inside k hk).1,(norm_add_le _ _).trans ((add_le_add (h.inside k hk).2 (h'.inside k hk).2).trans_eq (by ring))⟩
  outside k F hF := (h.outside k F hF).add_left (h'.outside k F hF)

omit [NeZero d] in
theorem Expands.add {K : ℕ} {Z Z' : Joint Ω d n} (h : Expands A b D K Z) (h' : Expands A' b' D K Z') : Expands (fun k => A k+A' k) (b+b') D K (Z+Z') := by
  have h₁ : Z+Z'-∑ k ∈ range (K+1), (A k+A' k) = (Z-∑ k ∈ range (K+1), A k)+(Z'-∑ k ∈ range (K+1), A' k) := by
    rw [sum_add_distrib]
    abel
  rw [Expands,h₁]
  exact (norm_add_le _ _).trans ((add_le_add h h').trans_eq (by ring))

end Terms

section Back
variable {e : ℕ}

/-- A later step of the row of a register does not change an operator near the first site. -/
theorem back_fixed (f : Emb κ Ω) {W : Steps (Joint κ d n)} (hW : RowSystem W e) {m : ℕ} {E : Joint Ω d n} (hE : OnSites (between n 0 m) E)
    (hc : ∀ F, Commute E (auxHom Ω (Cfg d n) (f F))) {x : ℕ} (hx : m+e ≤ x) :
    turnBy (extendStar (Cfg d n) f (rowMatrix W 0 x))ᴴ E = turnBy (extendStar (Cfg d n) f (rowMatrix W 0 (m+e)))ᴴ E := by
  induction x,hx using Nat.le_induction with
  | base => rfl
  | succ x hx ih =>
    have k₁ : rowMatrix W 0 (x+1) = (W (x-e) x : Joint κ d n)*rowMatrix W 0 x := by
      have k₂ : Window.row W 0 (x+1) = W (x-e) x*Window.row W 0 x := by
        rw [Window.row_step W (Nat.zero_le x),hW.memory (Nat.zero_le (x-e)) (by omega)]
      exact congrArg Subtype.val k₂
    let u : Joint Ω d n := extendStar (Cfg d n) f (W (x-e) x : Joint κ d n)
    have k₂ : Commute E u := separate_commute f (S:=between n (x-e) (x+1)) (S':=between n 0 m)
      (disjoint_left.mpr fun i hi hi' => by rw [mem_between] at hi hi'; omega) (hW.step_sites (Nat.sub_le x e)) hE hc
    have k₃ : uᴴ*u = 1 := by
      have k₄ : uᴴ = extendStar (Cfg d n) f (W (x-e) x : Joint κ d n)ᴴ := (map_star (extendStar (Cfg d n) f) _).symm
      have k₅ : (W (x-e) x : Joint κ d n)ᴴ*(W (x-e) x : Joint κ d n) = 1 := Unitary.coe_star_mul_self (W (x-e) x)
      rw [k₄,← map_mul,k₅,map_one]
    have k₄ : turnBy uᴴ E = E := by
      rw [turnBy,conjTranspose_conjTranspose,Matrix.mul_assoc,k₂.eq,← Matrix.mul_assoc,k₃,Matrix.one_mul]
    rw [k₁,map_mul,conjTranspose_mul,← turnBy_comp]
    change turnBy _ (turnBy uᴴ E) = _
    rw [k₄,ih]

variable {ι : Type} {R : Registers Ω ι} {c : ℝ} (P : RegisterRows R d e c)

/-- The rows of a list change an operator near the first site into an operator on a bounded interval. -/
theorem list_back {L : List ι} (hL : L.Nodup) {m : ℕ} {E : Joint Ω d n} (hE : OnSites (between n 0 m) E)
    (hc : ∀ i ∈ L, ∀ F, Commute E (auxHom Ω (Cfg d n) (R.put i F))) : ∃ E' : Joint Ω d n, OnSites (between n 0 (m+L.length*e)) E' ∧
      (∀ F ∈ R.commutant L, Commute E (auxHom Ω (Cfg d n) F) → Commute E' (auxHom Ω (Cfg d n) F)) ∧
      ∀ x, m+L.length*e ≤ x → turnBy (P.list n L 0 x : Joint Ω d n)ᴴ E = E' := by
  induction L generalizing m E with
  | nil =>
    refine ⟨E,by simpa using hE,fun F _ h => h,fun x _ => ?_⟩
    change turnBy (1 : Joint Ω d n)ᴴ E = E
    rw [conjTranspose_one,turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
  | cons i L ih =>
    have h₁ := List.nodup_cons.mp hL
    have hW := (P.near i n).toRowSystem
    let U (x : ℕ) : Joint Ω d n := extendStar (Cfg d n) (R.put i) (rowMatrix (P.steps i n) 0 x)
    let E₁ := turnBy (U (m+e))ᴴ E
    have hs : (U (m+e))ᴴ = extendStar (Cfg d n) (R.put i) (rowMatrix (P.steps i n) 0 (m+e))ᴴ := (map_star (extendStar (Cfg d n) (R.put i)) _).symm
    have hE₁ : OnSites (between n 0 (m+e)) E₁ :=
      turn_sites ((hW.sites (Nat.zero_le _)).extend (R.put i)).star (hE.mono (between_mono le_rfl (Nat.le_add_right m e)))
    have hc₁ {F : Mat Ω} (hF : ∀ X, Commute (R.put i X) F) (hEF : Commute E (auxHom Ω (Cfg d n) F)) : Commute E₁ (auxHom Ω (Cfg d n) F) := by
      have k₁ (Z : Joint (SymIdx 2 (R.size i)) d n) : Commute (extendStar (Cfg d n) (R.put i) Z) (auxHom Ω (Cfg d n) F) := extendStar_commutes (R.put i) Z F hF
      refine ((show Commute (U (m+e))ᴴ _ by rw [hs]; exact k₁ _).mul_left hEF).mul_left ?_
      rw [conjTranspose_conjTranspose]
      exact k₁ _
    obtain ⟨E',h₂,h₃,h₄⟩ := ih h₁.2 hE₁ fun j hj F => hc₁ (fun X => R.apart i j (fun hh => h₁.1 (hh ▸ hj)) X F) (hc j (List.mem_cons_of_mem i hj) F)
    have hlen : m+(i :: L).length*e = m+e+L.length*e := by rw [List.length_cons]; ring
    refine ⟨E',by rwa [hlen],fun F hF hEF => h₃ F (R.commutant_cons hF) (hc₁ (hF i List.mem_cons_self) hEF),fun x hx => ?_⟩
    rw [hlen] at hx
    rw [← h₄ x hx]
    change turnBy (U x*(P.list n L 0 x : Joint Ω d n))ᴴ E = _
    rw [conjTranspose_mul,← turnBy_comp]
    congr 1
    exact back_fixed (R.put i) hW hE (hc i List.mem_cons_self) (le_trans (Nat.le_add_right _ _) hx)

/-- Operators on the first sites with supports that grow to the right and norms that decrease fast. They commute with the matrices of a set of other registers. -/
structure Heads (m e : ℕ) (b D : ℝ) (𝔠 : Set (Mat Ω)) (A : ℕ → Joint Ω d n) : Prop where
  inside : ∀ k, m+(k+1)*e ≤ n → OnSites (between n 0 (m+k*e)) (A k) ∧ ‖A k‖ ≤ b*(D^k/(k ! : ℝ))
  outside : ∀ k, ∀ F ∈ 𝔠, Commute (A k) (auxHom Ω (Cfg d n) F)

omit [NeZero d] in
theorem Heads.mono {m : ℕ} {b b' D D' : ℝ} {𝔠 𝔠' : Set (Mat Ω)} {A : ℕ → Joint Ω d n} (h : Heads m e b D 𝔠 A) (hb : 0 ≤ b) (hb' : b ≤ b') (hD : 0 ≤ D) (hD' : D ≤ D')
    (hc : 𝔠' ⊆ 𝔠) : Heads m e b' D' 𝔠' A where
  inside k hk := ⟨(h.inside k hk).1,(h.inside k hk).2.trans (by have := hb.trans hb'; gcongr)⟩
  outside k F hF := h.outside k F (hc hF)

omit [NeZero d] in
theorem Heads.add {m : ℕ} {b b' D : ℝ} {𝔠 : Set (Mat Ω)} {A A' : ℕ → Joint Ω d n} (h : Heads m e b D 𝔠 A) (h' : Heads m e b' D 𝔠 A') :
    Heads m e (b+b') D 𝔠 (fun k => A k+A' k) where
  inside k hk := ⟨(h.inside k hk).1.add (h'.inside k hk).1,(norm_add_le _ _).trans ((add_le_add (h.inside k hk).2 (h'.inside k hk).2).trans_eq (by ring))⟩
  outside k F hF := (h.outside k F hF).add_left (h'.outside k F hF)

omit [NeZero d] in
theorem Heads.single {m : ℕ} {b : ℝ} {𝔠 : Set (Mat Ω)} {Z : Joint Ω d n} (hZ : OnSites (between n 0 m) Z) (hb : ‖Z‖ ≤ b) (hc : ∀ F ∈ 𝔠, Commute Z (auxHom Ω (Cfg d n) F)) :
    Heads m e b 0 𝔠 (fun k => if k = 0 then Z else 0) ∧ ∀ K, Expands (fun k => if k = 0 then Z else 0) b 0 K Z := by
  refine ⟨⟨fun k _ => ?_,fun k F hF => ?_⟩,fun K => ?_⟩
  · beta_reduce
    by_cases h : k = 0
    · subst h
      rw [ite_eq_left rfl,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,Nat.zero_mul,Nat.add_zero]
      exact ⟨hZ,hb⟩
    · rw [ite_eq_right h,norm_zero,zero_pow h,zero_div,mul_zero]
      exact ⟨OnSites.zero,le_rfl⟩
  · beta_reduce
    by_cases h : k = 0
    · rw [ite_eq_left h]
      exact hc F hF
    · rw [ite_eq_right h]
      exact Commute.zero_left _
  · rw [Expands,Finset.sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.succ_pos K)),sub_self,norm_zero,zero_pow (Nat.succ_ne_zero K),zero_div,mul_zero]

/-- Conjugation of operators near the first site by the inverse of the row of a register that does not occur in them. -/
theorem Heads.turn {m : ℕ} {b D ε : ℝ} {𝔠 𝔠' : Set (Mat Ω)} {A : ℕ → Joint Ω d n} (h : Heads m e b D 𝔠 A) (hm : e ≤ m) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (f : Emb κ Ω) {W : Steps (Joint κ d n)} (hW : NearRow W e ε) (hε : 0 ≤ ε) (h₁ : ∀ F, f F ∈ 𝔠) (h₂ : 𝔠' ⊆ 𝔠) (h₃ : ∀ F ∈ 𝔠', ∀ X, Commute (f X) F) :
    ∃ B : ℕ → Joint Ω d n, Heads m e b (D+2*ε) 𝔠' B ∧
      ∀ K Z, m+(K+1)*e ≤ n → Expands A b D K Z → Expands B b (D+2*ε) K (turnBy (extendStar (Cfg d n) f (rowMatrix W 0 n))ᴴ Z) := by
  let Φ := extendStar (Cfg d n) f
  let c (k : ℕ) := m+k*e
  let ρ (k : ℕ) : Joint Ω d n := (Φ (rowMatrix W 0 (c k)))ᴴ
  let J (k : ℕ) : Joint Ω d n := (Φ (join W (c k-e) (c k) (c k+e) : Joint κ d n))ᴴ
  let X (k : ℕ) := turnBy (ρ k) (A k)
  let Y (k : ℕ) := turnBy (ρ k) (turnBy (J k) (A k)-A k)
  have hu {U : Joint κ d n} (h : U*Uᴴ = 1) : (Φ U)ᴴᴴ*(Φ U)ᴴ = 1 := by
    have k₁ : (Φ U)ᴴ = Φ Uᴴ := (map_star Φ U).symm
    rw [conjTranspose_conjTranspose,k₁,← map_mul,h,map_one]
  have hR := hW.toRowSystem
  have hc (k : ℕ) (hk : m+(k+1)*e ≤ n) : c k+e ≤ n ∧ e ≤ c k ∧ c (k+1) = c k+e := by
    have k₁ : (k+1)*e = k*e+e := by ring
    simp only [c]
    omega
  have hρ (k : ℕ) : (ρ k)ᴴ*ρ k = 1 := hu (rowMatrix_unit (T:=W) 0 (c k)).1
  have hJ (k : ℕ) : (J k)ᴴ*J k = 1 := hu (Unitary.coe_mul_star_self (join W (c k-e) (c k) (c k+e)))
  have hφ (k : ℕ) (F : Mat κ) : Commute (A k) (auxHom Ω (Cfg d n) (f F)) := h.outside k _ (h₁ F)
  have hturn (k : ℕ) (hk : m+(k+1)*e ≤ n) : turnBy (Φ (rowMatrix W 0 n))ᴴ (A k) = X k+Y k := by
    obtain ⟨p₁,p₂,p₃⟩ := hc k hk
    have k₁ : rowMatrix W 0 n = rowMatrix W (c k) n*(join W (c k-e) (c k) (c k+e) : Joint κ d n)*rowMatrix W 0 (c k) :=
      hR.split_row (Nat.zero_le _) (Nat.sub_add_cancel p₂).le p₁
    have k₂ : Commute (A k) (Φ (rowMatrix W (c k) n)) := separate_commute f (S:=between n (c k) n) (S':=between n 0 (c k))
      (disjoint_left.mpr fun i hi hi' => by rw [mem_between] at hi hi'; omega) (hR.sites (by omega)) (h.inside k hk).1 (hφ k)
    have k₃ : turnBy (Φ (rowMatrix W (c k) n))ᴴ (A k) = A k := by
      rw [turnBy,conjTranspose_conjTranspose,Matrix.mul_assoc,k₂.eq,← Matrix.mul_assoc]
      have k₄ := hu (rowMatrix_unit (T:=W) (c k) n).1
      rw [conjTranspose_conjTranspose] at k₄
      rw [mul_eq_one_comm.mp k₄,Matrix.one_mul]
    rw [k₁,map_mul,map_mul,conjTranspose_mul,conjTranspose_mul,← turnBy_comp,← turnBy_comp,k₃]
    change turnBy (ρ k) (turnBy (J k) (A k)) = turnBy (ρ k) (A k)+turnBy (ρ k) (turnBy (J k) (A k)-A k)
    rw [← turnBy_add,add_sub_cancel]
  have hY (k : ℕ) (hk : m+(k+1)*e ≤ n) : ‖Y k‖ ≤ 2*ε*(b*(D^k/(k ! : ℝ))) := by
    obtain ⟨p₁,p₂,p₃⟩ := hc k hk
    rw [turnBy_norm_eq (hρ k)]
    refine (turn_near (hJ k)).trans ?_
    have k₁ : ‖J k-1‖ ≤ ε := by
      have k₂ : J k-1 = (Φ ((join W (c k-e) (c k) (c k+e) : Joint κ d n)-1))ᴴ := by rw [map_sub,map_one,conjTranspose_sub,conjTranspose_one]
      rw [k₂,l2_opNorm_conjTranspose]
      exact (NonUnitalStarAlgHom.norm_apply_le Φ _).trans (hW.near (c k) p₂ p₁)
    have k₃ := (h.inside k hk).2
    gcongr
  have hX (k : ℕ) (hk : m+(k+1)*e ≤ n) : ‖X k‖ ≤ b*(D^k/(k ! : ℝ)) := (turnBy_norm_eq (hρ k) _).le.trans (h.inside k hk).2
  have hsρ (k : ℕ) {a : ℕ} (ha : c k ≤ a) : OnSites (between n 0 a) (ρ k) := (((hR.sites (Nat.zero_le _)).extend f).mono (between_mono le_rfl ha)).star
  have hsX (k : ℕ) (hk : m+(k+1)*e ≤ n) : OnSites (between n 0 (c k)) (X k) := turn_sites (hsρ k le_rfl) (h.inside k hk).1
  have hsY (k : ℕ) (hk : m+(k+1)*e ≤ n) : OnSites (between n 0 (c (k+1))) (Y k) := by
    obtain ⟨p₁,p₂,p₃⟩ := hc k hk
    rw [p₃]
    have k₁ : OnSites (between n 0 (c k+e)) (A k) := (h.inside k hk).1.mono (between_mono le_rfl (Nat.le_add_right _ _))
    have k₂ : OnSites (between n 0 (c k+e)) (J k) := (((hR.join_sites (Nat.sub_le (c k) e)).extend f).mono (between_mono (Nat.zero_le _) le_rfl)).star
    exact turn_sites (hsρ k (Nat.le_add_right _ _)) ((turn_sites k₂ k₁).sub k₁)
  have hcu (Z : Joint κ d n) {F : Mat Ω} (hF : F ∈ 𝔠') : Commute (Φ Z) (auxHom Ω (Cfg d n) F) := extendStar_commutes f Z F (h₃ F hF)
  have hct (U : Joint κ d n) {Z : Joint Ω d n} {F : Mat Ω} (hF : F ∈ 𝔠') (hZ : Commute Z (auxHom Ω (Cfg d n) F)) :
      Commute (turnBy (Φ U)ᴴ Z) (auxHom Ω (Cfg d n) F) := by
    have k₁ : (Φ U)ᴴ = Φ Uᴴ := (map_star Φ U).symm
    exact ((by rw [k₁]; exact hcu _ hF : Commute (Φ U)ᴴ _).mul_left hZ).mul_left (by rw [conjTranspose_conjTranspose]; exact hcu _ hF)
  refine ⟨joinTerms X Y,⟨fun k hk => ?_,fun k F hF => ?_⟩,fun K Z hK hr => ?_⟩
  · have hprev {j : ℕ} (hj : j+1 = k) : m+(j+1)*e ≤ n := by
      subst hj
      have : (j+1+1)*e = (j+1)*e+e := by ring
      omega
    refine ⟨?_,joinTerms_norm hb hD hε (hX k hk) fun j hj => hY j (hprev hj)⟩
    cases k with
    | zero => exact hsX 0 hk
    | succ k => exact (hsX (k+1) hk).add (hsY k (hprev rfl))
  · have hF' (k : ℕ) := h.outside k F (h₂ hF)
    cases k with
    | zero => exact hct _ hF (hF' 0)
    | succ k => exact (hct _ hF (hF' (k+1))).add_left (hct _ hF ((hct _ hF (hF' k)).sub_left (hF' k)))
  · refine joinTerms_expands hb hD hε (hu (rowMatrix_unit (T:=W) 0 n).1) (fun k hk => hturn k ?_) (hY K hK) hr
    have : (k+1)*e ≤ (K+1)*e := Nat.mul_le_mul_right e (by omega)
    omega

/-- The inverse rows of a list turn an operator near the first site into a sum of operators with growing supports. -/
theorem Heads.list {L : List ι} (hL : L.Nodup) {m : ℕ} (hm : e ≤ m) {b D : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D) {𝔠 : Set (Mat Ω)} {A : ℕ → Joint Ω d n} (h : Heads m e b D 𝔠 A)
    (hc : ∀ i ∈ L, ∀ F, R.put i F ∈ 𝔠) : ∃ B : ℕ → Joint Ω d n, Heads m e b (D+P.load L) (R.commutant L ∩ 𝔠) B ∧
      ∀ K Z, m+(K+1)*e ≤ n → Expands A b D K Z → Expands B b (D+P.load L) K (turnBy (P.list n L 0 n : Joint Ω d n)ᴴ Z) := by
  induction L generalizing A D 𝔠 with
  | nil =>
    have h₀ : P.load [] = 0 := rfl
    refine ⟨A,by rw [h₀,add_zero]; exact ⟨h.inside,fun k F hF => h.outside k F hF.2⟩,fun K Z _ hZ => ?_⟩
    change Expands A b _ K (turnBy (1 : Joint Ω d n)ᴴ Z)
    rwa [h₀,add_zero,conjTranspose_one,turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
  | cons i L ih =>
    have h₁ := List.nodup_cons.mp hL
    have hε : 0 ≤ c/R.size i := div_nonneg P.positive (Nat.cast_nonneg _)
    obtain ⟨A',h₂,h₃⟩ := h.turn (𝔠':={F | ∀ X, Commute (R.put i X) F} ∩ 𝔠) hm hb hD (R.put i) (P.near i n) hε (hc i List.mem_cons_self) Set.inter_subset_right fun F hF => hF.1
    obtain ⟨B,h₄,h₅⟩ := ih h₁.2 (by positivity) h₂ fun j hj F => ⟨fun X => R.apart i j (fun hh => h₁.1 (hh ▸ hj)) X F,hc j (List.mem_cons_of_mem i hj) F⟩
    have h₆ : D+P.load (i :: L) = D+2*(c/R.size i)+P.load L := by
      rw [RegisterRows.load,List.map_cons,List.sum_cons,add_assoc]
      rfl
    rw [h₆]
    refine ⟨B,⟨h₄.inside,fun k F hF => h₄.outside k F ⟨R.commutant_cons hF.1,fun X => hF.1 i List.mem_cons_self X,hF.2⟩⟩,fun K Z hK hZ => ?_⟩
    have h₇ := h₅ K _ hK (h₃ K Z hK hZ)
    rw [turnBy_comp,← conjTranspose_mul] at h₇
    exact h₇

/-- The rows of a list turn an operator at a cut into a sum of layers. -/
theorem list_terms {L : List ι} (hL : L.Nodup) {x y : ℕ} (hxy : x ≤ y) (hxn : x ≤ n) {b : ℝ} {Z : Joint Ω d n} (hZ : OnSites (between n (x-e) y) Z) (hb : ‖Z‖ ≤ b)
    (hc : ∀ i ∈ L, ∀ F, Commute Z (auxHom Ω (Cfg d n) (R.put i F))) : ∃ A : ℕ → Joint Ω d n,
      Terms x y e b (P.load L) (R.commutant L ∩ {F | Commute Z (auxHom Ω (Cfg d n) F)}) A ∧ A 0 = turnBy (P.list n L (x-e) x : Joint Ω d n) Z ∧
      ∀ l K, l+(K+2)*e ≤ x → Expands A b (P.load L) K (turnBy (P.list n L l x : Joint Ω d n) Z) := by
  have hb' : 0 ≤ b := (norm_nonneg _).trans hb
  induction L with
  | nil =>
    obtain ⟨h₁,h₂⟩ := Terms.single (x:=x) (𝔠:=R.commutant [] ∩ {F | Commute Z (auxHom Ω (Cfg d n) F)}) hZ hb fun F hF => hF.2
    have h₃ : turnBy (1 : Joint Ω d n) Z = Z := by rw [turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
    refine ⟨_,h₁,?_,fun l K _ => ?_⟩
    · change (if 0 = 0 then Z else 0) = turnBy (1 : Joint Ω d n) Z
      rw [h₃,ite_eq_left rfl]
    · change Expands _ b 0 K (turnBy (1 : Joint Ω d n) Z)
      rw [h₃]
      exact h₂ K
  | cons i L ih =>
    have h₁ := List.nodup_cons.mp hL
    obtain ⟨A,h₂,h₃,h₄⟩ := ih h₁.2 fun j hj => hc j (List.mem_cons_of_mem i hj)
    obtain ⟨B,h₅,h₆,h₇⟩ := h₂.turn (𝔠':=R.commutant (i :: L) ∩ {F | Commute Z (auxHom Ω (Cfg d n) F)}) hxy hxn hb' (P.load_nonneg L) (R.put i) (P.near i n)
      (div_nonneg P.positive (Nat.cast_nonneg _)) (fun F => ⟨R.put_commutant h₁.1 F,hc i List.mem_cons_self F⟩)
      (fun F hF => ⟨R.commutant_cons hF.1,hF.2⟩) (fun F hF X => hF.1 i List.mem_cons_self X)
    have h₈ : P.load (i :: L) = P.load L+2*(c/R.size i) := by
      rw [RegisterRows.load,List.map_cons,List.sum_cons,add_comm]
      rfl
    have h₉ (l : ℕ) : (P.list n (i :: L) l x : Joint Ω d n) = extendStar (Cfg d n) (R.put i) (rowMatrix (P.steps i n) l x)*(P.list n L l x : Joint Ω d n) := rfl
    refine ⟨B,by rw [h₈]; exact h₅,?_,fun l K hK => ?_⟩
    · rw [h₆,h₃,h₉,turnBy_comp]
    · rw [h₈,h₉,← turnBy_comp]
      exact h₇ l K _ hK (h₄ l K hK)

end Back

section Energy
variable {ι : Type} {R : Registers Ω ι} {e : ℕ} {c : ℝ} (P : RegisterRows R d e c) (η : Bond d) (n : ℕ)

/-- The terms at the two ends of the rows of single registers in a chain. The rows take the energy with a term at the first site to the energy with
a term at the cut. Each term is a small operator plus the change of a fixed operator near the end by the rows. The rows of the first or last sites change this operator
in nearly the same way as the complete rows. -/
structure RegisterEnds (τ : ι → ℝ) (μ : ℝ) where
  enter : ∀ i, Joint (SymIdx 2 (R.size i)) d (n+1)
  leave : ∀ i, ℕ → Joint (SymIdx 2 (R.size i)) d (n+1)
  first : Obs d (n+1)
  last : ℕ → Obs d (n+1)
  enter_herm : ∀ i, (enter i)ᴴ = enter i
  leave_herm : ∀ i x, (leave i x)ᴴ = leave i x
  enter_sites : ∀ i, OnSites (between (n+1) 0 e) (enter i)
  leave_sites : ∀ i x, OnSites (between (n+1) (x-e) x) (leave i x)
  first_sites : ∀ y ∉ between (n+1) 0 e, (siteMU y).Comm first
  last_sites : ∀ x, ∀ y ∉ between (n+1) (x-e) x, (siteMU y).Comm (last x)
  first_herm : firstᴴ = first
  last_herm : ∀ x, (last x)ᴴ = last x
  first_norm : ‖first‖ ≤ μ
  last_norm : ∀ x, ‖last x‖ ≤ μ
  enter_near : ∀ i, ‖enter i-(siteHom _ _ first-turnBy (rowMatrix (P.steps i (n+1)) 0 e)ᴴ (siteHom _ _ first))‖ ≤ c/R.size i
  leave_near : ∀ i x, ‖leave i x-(siteHom _ _ (last x)-turnBy (rowMatrix (P.steps i (n+1)) (x-e) x) (siteHom _ _ (last x)))‖ ≤ c/R.size i
  first_short : e ≤ n+1 → ∀ i, ‖turnBy (rowMatrix (P.steps i (n+1)) 0 (n+1))ᴴ (siteHom _ _ first)-turnBy (rowMatrix (P.steps i (n+1)) 0 e)ᴴ (siteHom _ _ first)‖ ≤ τ i
  last_short : ∀ i x, e ≤ x → x ≤ n+1 → ‖turnBy (rowMatrix (P.steps i (n+1)) 0 x) (siteHom _ _ (last x))-turnBy (rowMatrix (P.steps i (n+1)) (x-e) x) (siteHom _ _ (last x))‖ ≤ τ i
  train : ∀ i x, e ≤ x → x ≤ n+1 → ‖turnBy (rowMatrix (P.steps i (n+1)) 0 x) (siteHom _ _ (energyBefore η n x)+enter i)-
    (siteHom _ _ (energyBefore η n x)+leave i x)‖ ≤ τ i

namespace RegisterEnds
variable {P η n} {τ : ι → ℝ} {μ : ℝ} (E : RegisterEnds P η n τ μ)

/-- The term at the first sites for a list of registers. -/
def incoming : List ι → Joint Ω d (n+1)
  | [] => 0
  | i :: L => incoming L+turnBy (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))ᴴ (extendStar (Cfg d (n+1)) (R.put i) (E.enter i))

/-- The term at a cut for a list of registers. -/
def outgoing (x : ℕ) : List ι → Joint Ω d (n+1)
  | [] => 0
  | i :: L => extendStar (Cfg d (n+1)) (R.put i) (E.leave i x)+turnBy (extendStar (Cfg d (n+1)) (R.put i) (rowMatrix (P.steps i (n+1)) 0 x)) (outgoing x L)

theorem list_unit (L : List ι) (l k : ℕ) : (P.list (n+1) L l k : Joint Ω d (n+1))*(P.list (n+1) L l k : Joint Ω d (n+1))ᴴ = 1 ∧
    (P.list (n+1) L l k : Joint Ω d (n+1))ᴴ*(P.list (n+1) L l k : Joint Ω d (n+1)) = 1 :=
  ⟨Unitary.coe_mul_star_self (P.list (n+1) L l k),Unitary.coe_star_mul_self (P.list (n+1) L l k)⟩

theorem lift_unit (i : ι) (l k : ℕ) : (extendStar (Cfg d (n+1)) (R.put i) (rowMatrix (P.steps i (n+1)) l k))ᴴ*
    extendStar (Cfg d (n+1)) (R.put i) (rowMatrix (P.steps i (n+1)) l k) = 1 :=
  Unitary.coe_star_mul_self (liftRow (R.put i) (P.steps i (n+1)) l k)

omit [NeZero d] in
theorem lift_star (i : ι) (X : Joint (SymIdx 2 (R.size i)) d (n+1)) :
    (extendStar (Cfg d (n+1)) (R.put i) X)ᴴ = extendStar (Cfg d (n+1)) (R.put i) Xᴴ := (map_star (extendStar (Cfg d (n+1)) (R.put i)) X).symm

omit [NeZero d] in
theorem lift_norm (i : ι) (X : Joint (SymIdx 2 (R.size i)) d (n+1)) : ‖extendStar (Cfg d (n+1)) (R.put i) X‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le _ X

theorem load_cons (i : ι) (L : List ι) : P.load (i :: L) = P.load L+2*(c/R.size i) := by
  rw [RegisterRows.load,List.map_cons,List.sum_cons,add_comm]
  rfl

theorem incoming_herm (L : List ι) : (E.incoming L)ᴴ = E.incoming L := by
  induction L with
  | nil => exact conjTranspose_zero
  | cons i L ih => rw [incoming,conjTranspose_add,ih,← turnBy_star,lift_star,E.enter_herm]

theorem outgoing_herm (x : ℕ) (L : List ι) : (E.outgoing x L)ᴴ = E.outgoing x L := by
  induction L with
  | nil => exact conjTranspose_zero
  | cons i L ih => rw [outgoing,conjTranspose_add,lift_star,E.leave_herm,← turnBy_star,ih]

theorem turn_two {U X : Joint Ω d (n+1)} (hU : Uᴴ*U = 1) (hX : ‖X‖ ≤ μ) : ‖X-turnBy U X‖ ≤ 2*μ := by
  refine (norm_sub_le _ _).trans ?_
  rw [turnBy_norm_eq hU]
  linarith

omit [NeZero d] in
theorem site_norm (α : Type) [Fintype α] [DecidableEq α] {X : Obs d (n+1)} (h : ‖X‖ ≤ μ) : ‖siteHom α (Cfg d (n+1)) X‖ ≤ μ := (norm_siteHom α X).trans h

include E in
theorem size_nonneg : 0 ≤ μ := (norm_nonneg _).trans E.first_norm

theorem enter_norm (i : ι) : ‖E.enter i‖ ≤ c/R.size i+2*μ := by
  have h₁ := E.enter_near i
  have h₂ : ‖siteHom (SymIdx 2 (R.size i)) _ E.first-turnBy (rowMatrix (P.steps i (n+1)) 0 e)ᴴ (siteHom _ _ E.first)‖ ≤ 2*μ :=
    turn_two (by rw [conjTranspose_conjTranspose]; exact (rowMatrix_unit 0 e).1) (site_norm _ E.first_norm)
  have h₃ := norm_add_le (E.enter i-(siteHom _ _ E.first-turnBy (rowMatrix (P.steps i (n+1)) 0 e)ᴴ (siteHom _ _ E.first))) (siteHom _ _ E.first-turnBy (rowMatrix (P.steps i (n+1)) 0 e)ᴴ (siteHom _ _ E.first))
  rw [sub_add_cancel] at h₃
  linarith

theorem leave_norm (i : ι) (x : ℕ) : ‖E.leave i x‖ ≤ c/R.size i+2*μ := by
  have h₁ := E.leave_near i x
  have h₂ : ‖siteHom (SymIdx 2 (R.size i)) _ (E.last x)-turnBy (rowMatrix (P.steps i (n+1)) (x-e) x) (siteHom _ _ (E.last x))‖ ≤ 2*μ :=
    turn_two (rowMatrix_unit (x-e) x).2 (site_norm _ (E.last_norm x))
  have h₃ := norm_add_le (E.leave i x-(siteHom _ _ (E.last x)-turnBy (rowMatrix (P.steps i (n+1)) (x-e) x) (siteHom _ _ (E.last x)))) (siteHom _ _ (E.last x)-turnBy (rowMatrix (P.steps i (n+1)) (x-e) x) (siteHom _ _ (E.last x)))
  rw [sub_add_cancel] at h₃
  linarith

theorem incoming_norm (L : List ι) : ‖E.incoming L‖ ≤ P.load L+2*μ*L.length := by
  induction L with
  | nil =>
    rw [incoming,norm_zero,List.length_nil,Nat.cast_zero,mul_zero,add_zero]
    exact P.load_nonneg _
  | cons i L ih =>
    have h₁ : 0 ≤ c/R.size i := div_nonneg P.positive (Nat.cast_nonneg _)
    rw [incoming,load_cons,List.length_cons]
    refine (norm_add_le _ _).trans ?_
    rw [turnBy_norm_eq (by rw [conjTranspose_conjTranspose]; exact (list_unit L 0 (n+1)).1)]
    have h₂ := (lift_norm i _).trans (E.enter_norm i)
    push_cast
    linarith

omit [NeZero d] in
/-- The term of one register at the first sites commutes with the other registers. -/
theorem lift_outside {i : ι} {L : List ι} (hi : i ∉ L) (X : Joint (SymIdx 2 (R.size i)) d (n+1)) : ∀ j ∈ L, ∀ F,
    Commute (extendStar (Cfg d (n+1)) (R.put i) X) (auxHom Ω (Cfg d (n+1)) (R.put j F)) :=
  fun j hj F => extendStar_commutes (R.put i) X _ fun Y => R.apart i j (fun hh => hi (hh ▸ hj)) Y F

theorem incoming_sites {L : List ι} (hL : L.Nodup) : OnSites (between (n+1) 0 (L.length*e)) (E.incoming L) := by
  induction L with
  | nil => exact OnSites.zero
  | cons i L ih =>
    have h₁ := List.nodup_cons.mp hL
    have h₂ : (i :: L).length*e = e+L.length*e := by rw [List.length_cons]; ring
    obtain ⟨E',h₃,-,h₄⟩ := list_back P h₁.2 ((E.enter_sites i).extend (R.put i)) (lift_outside h₁.1 _)
    rw [incoming]
    refine ((ih h₁.2).mono (between_mono le_rfl (by omega))).add ?_
    by_cases h₅ : e+L.length*e ≤ n+1
    · rw [h₄ (n+1) h₅,h₂]
      exact h₃
    · exact fun j hj => absurd (mem_between.mpr ⟨Nat.zero_le _,by have := j.isLt; omega⟩) hj

omit [NeZero d] in
omit [DecidableEq Ω] in
theorem turn_pair (U V H X X' Y Y₀ : Joint Ω d (n+1)) {X₀ : Joint Ω d (n+1)} (h : turnBy V X' = X₀) : turnBy (U*V) (H+(X+X'))-(H+(Y₀+turnBy U Y)) =
    turnBy U (turnBy V (H+X)-(H+Y))+(turnBy U (H+X₀)-(H+Y₀)) := by
  have k₂ (X Y : Joint Ω d (n+1)) : turnBy U (X-Y) = turnBy U X-turnBy U Y := by
    rw [turnBy,Matrix.mul_sub,Matrix.sub_mul]
    rfl
  rw [← turnBy_comp,← add_assoc,turnBy_add V,h,k₂,turnBy_add,turnBy_add U H Y,turnBy_add U H]
  abel

/-- The rows of a list move the energy with the incoming term to the energy with the outgoing term. -/
theorem list_train {L : List ι} (hL : L.Nodup) {x : ℕ} (he : e ≤ x) (hx : L.length*e ≤ x) (hxn : x ≤ n+1) :
    ‖turnBy (P.list (n+1) L 0 x : Joint Ω d (n+1)) (siteHom _ _ (energyBefore η n x)+E.incoming L)-(siteHom _ _ (energyBefore η n x)+E.outgoing x L)‖ ≤ (L.map τ).sum := by
  induction L with
  | nil =>
    have h₁ (X : Joint Ω d (n+1)) : turnBy (P.list (n+1) [] 0 x : Joint Ω d (n+1)) X = X := by
      change turnBy (1 : Joint Ω d (n+1)) X = X
      rw [turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
    rw [h₁,incoming,outgoing,sub_self,norm_zero]
    simp
  | cons i L ih =>
    have h₁ := List.nodup_cons.mp hL
    have h₂ : (i :: L).length*e = e+L.length*e := by rw [List.length_cons]; ring
    rw [h₂] at hx
    let V : Joint Ω d (n+1) := (P.list (n+1) L 0 x : Joint Ω d (n+1))
    let U : Joint Ω d (n+1) := extendStar (Cfg d (n+1)) (R.put i) (rowMatrix (P.steps i (n+1)) 0 x)
    let H : Joint Ω d (n+1) := siteHom _ _ (energyBefore η n x)
    let X₀ : Joint Ω d (n+1) := extendStar (Cfg d (n+1)) (R.put i) (E.enter i)
    let Y₀ : Joint Ω d (n+1) := extendStar (Cfg d (n+1)) (R.put i) (E.leave i x)
    obtain ⟨E',-,-,h₄⟩ := list_back P h₁.2 ((E.enter_sites i).extend (R.put i)) (lift_outside h₁.1 _)
    have h₅ : turnBy V (turnBy (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))ᴴ X₀) = X₀ := by
      rw [h₄ (n+1) (hx.trans hxn),← h₄ x hx]
      exact turnBy_restore (list_unit L 0 x).1 X₀
    have h₆ := ih h₁.2 (by omega)
    have h₇ : ‖turnBy U (H+X₀)-(H+Y₀)‖ ≤ τ i := by
      have k₁ : H = extendStar (Cfg d (n+1)) (R.put i) (siteHom _ _ (energyBefore η n x)) := (extendStar_site (R.put i) _).symm
      have k₂ : turnBy U (H+X₀)-(H+Y₀) = extendStar (Cfg d (n+1)) (R.put i) (turnBy (rowMatrix (P.steps i (n+1)) 0 x)
          (siteHom _ _ (energyBefore η n x)+E.enter i)-(siteHom _ _ (energyBefore η n x)+E.leave i x)) := by
        rw [map_sub,map_add,turnBy,turnBy,map_mul,map_mul,map_add,← lift_star,← k₁]
      rw [k₂]
      exact (lift_norm i _).trans (E.train i x he hxn)
    have h₈ := turn_pair U V H (E.incoming L) (turnBy (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))ᴴ X₀) (E.outgoing x L) Y₀ h₅
    have h₉ : ‖turnBy (U*V) (H+(E.incoming L+turnBy (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))ᴴ X₀))-(H+(Y₀+turnBy U (E.outgoing x L)))‖ ≤ (L.map τ).sum+τ i := by
      rw [h₈]
      refine (norm_add_le _ _).trans (add_le_add ?_ h₇)
      rw [turnBy_norm_eq (lift_unit i 0 x)]
      exact h₆
    rw [List.map_cons,List.sum_cons,add_comm (τ i)]
    exact h₉

omit [NeZero d] in
theorem site_sites {α : Type} [Fintype α] [DecidableEq α] {A : Finset (Fin (n+1))} {X : Obs d (n+1)} (h : ∀ y ∉ A, (siteMU y).Comm X) : OnSites A (siteHom α (Cfg d (n+1)) X) := fun y hy a b => by
  have h₁ := congrArg (siteHom α (Cfg d (n+1))) (h y hy a b)
  rwa [map_mul,map_mul] at h₁

/-- The small part of the term at the first sites. -/
def arrival (i : ι) : Joint (SymIdx 2 (R.size i)) d (n+1) := E.enter i-(siteHom _ _ E.first-turnBy (rowMatrix (P.steps i (n+1)) 0 e)ᴴ (siteHom _ _ E.first))

/-- The small part of the term at a cut. -/
def departure (i : ι) (x : ℕ) : Joint (SymIdx 2 (R.size i)) d (n+1) := E.leave i x-(siteHom _ _ (E.last x)-turnBy (rowMatrix (P.steps i (n+1)) (x-e) x) (siteHom _ _ (E.last x)))

theorem arrival_sites (i : ι) : OnSites (between (n+1) 0 e) (E.arrival i) := by
  have h₁ : OnSites (between (n+1) 0 e) (siteHom (SymIdx 2 (R.size i)) (Cfg d (n+1)) E.first) := site_sites E.first_sites
  exact (E.enter_sites i).sub (h₁.sub (turn_sites ((P.near i (n+1)).toRowSystem.sites (Nat.zero_le e)).star h₁))

theorem departure_sites (i : ι) (x : ℕ) : OnSites (between (n+1) (x-e) x) (E.departure i x) := by
  have h₁ : OnSites (between (n+1) (x-e) x) (siteHom (SymIdx 2 (R.size i)) (Cfg d (n+1)) (E.last x)) := site_sites (E.last_sites x)
  exact (E.leave_sites i x).sub (h₁.sub (turn_sites ((P.near i (n+1)).toRowSystem.sites (Nat.sub_le x e)) h₁))

/-- The sum of the small terms at the first sites, moved through the rows. -/
def arrivals : List ι → Joint Ω d (n+1)
  | [] => 0
  | i :: L => arrivals L+turnBy (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))ᴴ (extendStar (Cfg d (n+1)) (R.put i) (E.arrival i))

/-- The sum of the small terms at a cut, moved through the rows. -/
def departures (x : ℕ) : List ι → Joint Ω d (n+1)
  | [] => 0
  | i :: L => extendStar (Cfg d (n+1)) (R.put i) (E.departure i x)+turnBy (extendStar (Cfg d (n+1)) (R.put i) (rowMatrix (P.steps i (n+1)) 0 x)) (departures x L)

theorem departures_herm (x : ℕ) (L : List ι) : (E.departures x L)ᴴ = E.departures x L := by
  have h (i : ι) : (E.departure i x)ᴴ = E.departure i x := by
    have hb : (siteHom (SymIdx 2 (R.size i)) (Cfg d (n+1)) (E.last x))ᴴ = siteHom _ _ (E.last x) := by rw [conjTranspose_siteHom,E.last_herm]
    rw [departure,conjTranspose_sub,conjTranspose_sub,E.leave_herm,← turnBy_star,hb]
  induction L with
  | nil => exact conjTranspose_zero
  | cons i L ih => rw [departures,conjTranspose_add,lift_star,h,← turnBy_star,ih]

/-- The changes of the operator at the first sites by the single registers add up to its change by the whole list. -/
theorem incoming_near (hn : e ≤ n+1) (L : List ι) : ‖E.incoming L-(E.arrivals L+(siteHom _ _ E.first-turnBy (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))ᴴ (siteHom _ _ E.first)))‖ ≤ (L.map τ).sum := by
  induction L with
  | nil =>
    have h₁ : turnBy (P.list (n+1) [] 0 (n+1) : Joint Ω d (n+1))ᴴ (siteHom _ _ E.first) = siteHom _ _ E.first := by
      change turnBy (1 : Joint Ω d (n+1))ᴴ _ = _
      rw [conjTranspose_one,turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
    rw [h₁,incoming,arrivals,sub_self,add_zero,sub_self,norm_zero]
    simp
  | cons i L ih =>
    let a : Joint Ω d (n+1) := siteHom _ _ E.first
    let V : Joint Ω d (n+1) := (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))
    let Φ := extendStar (Cfg d (n+1)) (R.put i)
    let U := rowMatrix (P.steps i (n+1)) 0 (n+1)
    let U₀ := rowMatrix (P.steps i (n+1)) 0 e
    have ha : Φ (siteHom _ _ E.first) = a := extendStar_site (R.put i) _
    have hΦ (W : Joint (SymIdx 2 (R.size i)) d (n+1)) : Φ (turnBy Wᴴ (siteHom _ _ E.first)) = turnBy (Φ W)ᴴ a := by
      rw [turnBy,map_mul,map_mul,ha,conjTranspose_conjTranspose,turnBy,conjTranspose_conjTranspose]
      exact congrArg (· * a * Φ W) (lift_star i W).symm
    have h₁ : turnBy (P.list (n+1) (i :: L) 0 (n+1) : Joint Ω d (n+1))ᴴ a = turnBy Vᴴ (turnBy (Φ U)ᴴ a) := by
      rw [turnBy_comp,← conjTranspose_mul]
      rfl
    have h₂ : Φ (E.enter i) = Φ (E.arrival i)+(a-turnBy (Φ U₀)ᴴ a) := by
      have h : a-turnBy (Φ U₀)ᴴ a = Φ (siteHom _ _ E.first-turnBy U₀ᴴ (siteHom _ _ E.first)) := by rw [map_sub,hΦ,ha]
      rw [h,← map_add,arrival,sub_add_cancel]
    have h₃ : ‖turnBy (Φ U)ᴴ a-turnBy (Φ U₀)ᴴ a‖ ≤ τ i := by
      rw [← hΦ,← hΦ,← map_sub]
      exact (lift_norm i _).trans (E.first_short hn i)
    have hV : (Vᴴ)ᴴ*Vᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact (list_unit L 0 (n+1)).1
    change ‖(E.incoming L+turnBy Vᴴ (Φ (E.enter i)))-((E.arrivals L+turnBy Vᴴ (Φ (E.arrival i)))+(a-turnBy (P.list (n+1) (i :: L) 0 (n+1) : Joint Ω d (n+1))ᴴ a))‖ ≤ _
    have h₄ : (E.incoming L+turnBy Vᴴ (Φ (E.enter i)))-((E.arrivals L+turnBy Vᴴ (Φ (E.arrival i)))+(a-turnBy (P.list (n+1) (i :: L) 0 (n+1) : Joint Ω d (n+1))ᴴ a)) =
        (E.incoming L-(E.arrivals L+(a-turnBy Vᴴ a)))+turnBy Vᴴ (turnBy (Φ U)ᴴ a-turnBy (Φ U₀)ᴴ a) := by
      rw [h₁,h₂,turnBy_add,turnBy_sub,turnBy_sub]
      abel
    rw [h₄,List.map_cons,List.sum_cons,add_comm (τ i)]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    rw [turnBy_norm_eq hV]
    exact h₃

/-- The changes of the operator at a cut by the single registers add up to its change by the whole list. -/
theorem outgoing_near {x : ℕ} (he : e ≤ x) (hx : x ≤ n+1) (L : List ι) :
    ‖E.outgoing x L-(E.departures x L+(siteHom _ _ (E.last x)-turnBy (P.list (n+1) L 0 x : Joint Ω d (n+1)) (siteHom _ _ (E.last x))))‖ ≤ (L.map τ).sum := by
  induction L with
  | nil =>
    have h₁ : turnBy (P.list (n+1) [] 0 x : Joint Ω d (n+1)) (siteHom _ _ (E.last x)) = siteHom _ _ (E.last x) := by
      change turnBy (1 : Joint Ω d (n+1)) _ = _
      rw [turnBy,Matrix.one_mul,conjTranspose_one,Matrix.mul_one]
    rw [h₁,outgoing,departures,sub_self,add_zero,sub_self,norm_zero]
    simp
  | cons i L ih =>
    let b : Joint Ω d (n+1) := siteHom _ _ (E.last x)
    let V : Joint Ω d (n+1) := (P.list (n+1) L 0 x : Joint Ω d (n+1))
    let Φ := extendStar (Cfg d (n+1)) (R.put i)
    let U := rowMatrix (P.steps i (n+1)) 0 x
    let U₀ := rowMatrix (P.steps i (n+1)) (x-e) x
    have hb : Φ (siteHom _ _ (E.last x)) = b := extendStar_site (R.put i) _
    have hΦ (W : Joint (SymIdx 2 (R.size i)) d (n+1)) : Φ (turnBy W (siteHom _ _ (E.last x))) = turnBy (Φ W) b := by
      rw [turnBy,turnBy,map_mul,map_mul,hb,← lift_star]
    have h₁ : turnBy (P.list (n+1) (i :: L) 0 x : Joint Ω d (n+1)) b = turnBy (Φ U) (turnBy V b) := by
      rw [turnBy_comp]
      rfl
    have h₂ : Φ (E.leave i x) = Φ (E.departure i x)+(b-turnBy (Φ U₀) b) := by
      have h : b-turnBy (Φ U₀) b = Φ (siteHom _ _ (E.last x)-turnBy U₀ (siteHom _ _ (E.last x))) := by rw [map_sub,hΦ,hb]
      rw [h,← map_add,departure,sub_add_cancel]
    have h₃ : ‖turnBy (Φ U) b-turnBy (Φ U₀) b‖ ≤ τ i := by
      rw [← hΦ,← hΦ,← map_sub]
      exact (lift_norm i _).trans (E.last_short i x he hx)
    change ‖(Φ (E.leave i x)+turnBy (Φ U) (E.outgoing x L))-((Φ (E.departure i x)+turnBy (Φ U) (E.departures x L))+(b-turnBy (P.list (n+1) (i :: L) 0 x : Joint Ω d (n+1)) b))‖ ≤ _
    have h₄ : (Φ (E.leave i x)+turnBy (Φ U) (E.outgoing x L))-((Φ (E.departure i x)+turnBy (Φ U) (E.departures x L))+(b-turnBy (P.list (n+1) (i :: L) 0 x : Joint Ω d (n+1)) b)) =
        (turnBy (Φ U) b-turnBy (Φ U₀) b)+turnBy (Φ U) (E.outgoing x L-(E.departures x L+(b-turnBy V b))) := by
      rw [h₁,h₂,turnBy_sub,turnBy_add,turnBy_sub]
      abel
    rw [h₄,List.map_cons,List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add h₃ ?_)
    rw [turnBy_norm_eq (lift_unit i 0 x)]
    exact ih

/-- The sum of the small terms is a sum of layers at the cut. -/
theorem departures_terms {L : List ι} (hL : L.Nodup) {x : ℕ} (hxn : x ≤ n+1) : ∃ A : ℕ → Joint Ω d (n+1),
    Terms x x e (P.load L) (P.load L) (R.commutant L) A ∧ ∀ K, (K+2)*e ≤ x → Expands A (P.load L) (P.load L) K (E.departures x L) := by
  induction L with
  | nil =>
    obtain ⟨h₁,h₂⟩ := Terms.single (x:=x) (y:=x) (e:=e) (𝔠:=R.commutant []) (Z:=(0 : Joint Ω d (n+1))) (b:=P.load []) OnSites.zero
      (by rw [norm_zero]; exact P.load_nonneg _) fun F _ => Commute.zero_left _
    exact ⟨_,h₁,fun K _ => h₂ K⟩
  | cons i L ih =>
    have h₁ := List.nodup_cons.mp hL
    have hε : 0 ≤ c/R.size i := div_nonneg P.positive (Nat.cast_nonneg _)
    have hD := P.load_nonneg L
    obtain ⟨A,h₂,h₃⟩ := ih h₁.2
    obtain ⟨B,h₄,-,h₅⟩ := h₂.turn (𝔠':=R.commutant (i :: L)) le_rfl hxn hD hD (R.put i) (P.near i (n+1)) hε (R.put_commutant h₁.1)
      (fun F hF => R.commutant_cons hF) (fun F hF X => hF i List.mem_cons_self X)
    obtain ⟨h₆,h₇⟩ := Terms.single (x:=x) (y:=x) (e:=e) (b:=2*(c/R.size i)) (𝔠:=R.commutant (i :: L)) ((E.departure_sites i x).extend (R.put i))
      (((lift_norm i _).trans (E.leave_near i x)).trans (by linarith)) (fun F hF => extendStar_commutes (R.put i) _ F (fun X => hF i List.mem_cons_self X))
    have h₈ : 0 ≤ 2*(c/R.size i) := by linarith
    refine ⟨fun k => (if k = 0 then extendStar (Cfg d (n+1)) (R.put i) (E.departure i x) else 0)+B k,?_,fun K hK => ?_⟩
    rotate_left
    · rw [departures,load_cons,add_comm (P.load L)]
      rw [add_comm (P.load L)] at h₅
      exact ((h₇ K).mono le_rfl h₈ le_rfl (by linarith)).add (h₅ 0 K _ (by omega) (h₃ K hK))
    · rw [load_cons,add_comm (P.load L)]
      rw [add_comm (P.load L)] at h₄
      exact (h₆.mono le_rfl le_rfl h₈ le_rfl (by linarith) (fun _ hF => hF)).add h₄

/-- The sum of the small terms is a sum of operators near the first site with small norms. -/
theorem arrivals_heads {L : List ι} (hL : L.Nodup) : ∃ A : ℕ → Joint Ω d (n+1),
    Heads e e (P.load L) (P.load L) (R.commutant L) A ∧ ∀ K, e+(K+1)*e ≤ n+1 → Expands A (P.load L) (P.load L) K (E.arrivals L) := by
  induction L with
  | nil =>
    obtain ⟨h₁,h₂⟩ := Heads.single (m:=e) (e:=e) (𝔠:=R.commutant []) (Z:=(0 : Joint Ω d (n+1))) (b:=P.load []) OnSites.zero
      (by rw [norm_zero]; exact P.load_nonneg _) fun F _ => Commute.zero_left _
    exact ⟨_,h₁,fun K _ => h₂ K⟩
  | cons i L ih =>
    have h₁ := List.nodup_cons.mp hL
    have hε : 0 ≤ c/R.size i := div_nonneg P.positive (Nat.cast_nonneg _)
    have hD := P.load_nonneg L
    obtain ⟨A,h₂,h₃⟩ := ih h₁.2
    obtain ⟨h₄,h₅⟩ := Heads.single (e:=e) (𝔠:={F | ∀ X, Commute (R.put i X) F}) ((E.arrival_sites i).extend (R.put i)) ((lift_norm i _).trans (E.enter_near i))
      (fun F hF => extendStar_commutes (R.put i) _ F hF)
    obtain ⟨B,h₆,h₇⟩ := Heads.list P h₁.2 le_rfl hε le_rfl h₄ fun j hj F X => R.apart i j (fun hh => h₁.1 (hh ▸ hj)) X F
    rw [zero_add] at h₆ h₇
    have h₈ : P.load L ≤ P.load L+2*(c/R.size i) := by linarith
    refine ⟨fun k => A k+B k,?_,fun K hK => ?_⟩
    · rw [load_cons]
      refine ((h₂.mono hD le_rfl hD h₈ fun F hF => R.commutant_cons hF).add (h₆.mono (𝔠':=R.commutant (i :: L)) hε le_rfl hD h₈
        fun F hF => ⟨R.commutant_cons hF,fun X => hF i List.mem_cons_self X⟩)).mono (by linarith) (by linarith) (by linarith) le_rfl fun _ hF => hF
    · rw [arrivals,load_cons]
      exact (((h₃ K hK).mono le_rfl hD hD h₈).add ((h₇ K _ hK (h₅ K)).mono le_rfl hε hD h₈)).mono (by linarith) (by linarith) (by linarith) le_rfl

/-- The outgoing term is close to a sum of layers at the cut. -/
theorem outgoing_terms {L : List ι} (hL : L.Nodup) {x : ℕ} (hxn : x ≤ n+1) : ∃ (A : ℕ → Joint Ω d (n+1)) (Z : Joint Ω d (n+1)),
    Terms x x e (P.load L+2*μ) (P.load L) (R.commutant L) A ∧ (∀ K, (K+2)*e ≤ x → Expands A (P.load L+2*μ) (P.load L) K Z) ∧ (e ≤ x → ‖E.outgoing x L-Z‖ ≤ (L.map τ).sum) := by
  have hμ := E.size_nonneg
  have hD := P.load_nonneg L
  let b : Joint Ω d (n+1) := siteHom _ _ (E.last x)
  have hb : OnSites (between (n+1) (x-e) x) b := site_sites (E.last_sites x)
  have hb' : ‖b‖ ≤ μ := site_norm _ (E.last_norm x)
  have hc (F : Mat Ω) : Commute b (auxHom Ω (Cfg d (n+1)) F) := (aux_site_comm _ _).symm
  obtain ⟨A,h₁,h₂⟩ := E.departures_terms hL hxn
  obtain ⟨h₃,h₄⟩ := Terms.single (x:=x) (y:=x) (e:=e) (b:=μ) (𝔠:=R.commutant L) hb hb' fun F _ => hc F
  obtain ⟨B,h₅,-,h₆⟩ := list_terms (P:=P) hL (x:=x) (y:=x) le_rfl hxn (Z:=-b) (b:=μ) (fun y hy u v => by rw [Matrix.neg_mul,Matrix.mul_neg,hb y hy u v]) (by rwa [norm_neg]) fun i _ F => (hc _).neg_left
  have h₇ : turnBy (P.list (n+1) L 0 x : Joint Ω d (n+1)) (-b) = -turnBy (P.list (n+1) L 0 x : Joint Ω d (n+1)) b := by rw [turnBy,turnBy,Matrix.mul_neg,Matrix.neg_mul]
  have h₈ : P.load L+2*μ = P.load L+(μ+μ) := by ring
  rw [h₈]
  refine ⟨_,E.departures x L+(b+-turnBy (P.list (n+1) L 0 x : Joint Ω d (n+1)) b),h₁.add ((h₃.mono le_rfl le_rfl hμ le_rfl hD fun _ hF => hF).add (h₅.mono le_rfl le_rfl hμ hD le_rfl
    fun F hF => ⟨hF,(hc F).neg_left⟩)),fun K hK => ?_,fun he => ?_⟩
  · refine (h₂ K hK).add (((h₄ K).mono le_rfl hμ le_rfl hD).add ?_)
    rw [← h₇]
    exact h₆ 0 K (by omega)
  · rw [← sub_eq_add_neg b]
    exact E.outgoing_near he hxn L

/-- The incoming term of a list is close to a sum of operators near the first site. -/
theorem incoming_heads {L : List ι} (hL : L.Nodup) : ∃ (A : ℕ → Joint Ω d (n+1)) (Z : Joint Ω d (n+1)),
    Heads e e (P.load L+2*μ) (P.load L) (R.commutant L) A ∧ (∀ K, e+(K+1)*e ≤ n+1 → Expands A (P.load L+2*μ) (P.load L) K Z) ∧ (e ≤ n+1 → ‖E.incoming L-Z‖ ≤ (L.map τ).sum) := by
  have hμ := E.size_nonneg
  have hD := P.load_nonneg L
  let a : Joint Ω d (n+1) := siteHom _ _ E.first
  have ha : OnSites (between (n+1) 0 e) a := site_sites E.first_sites
  have ha' : ‖a‖ ≤ μ := site_norm _ E.first_norm
  have hc (F : Mat Ω) : Commute a (auxHom Ω (Cfg d (n+1)) F) := (aux_site_comm _ _).symm
  obtain ⟨A,h₁,h₂⟩ := E.arrivals_heads hL
  obtain ⟨h₃,h₄⟩ := Heads.single (m:=e) (e:=e) (b:=μ) (𝔠:=R.commutant L) ha ha' fun F _ => hc F
  obtain ⟨h₅,h₆⟩ := Heads.single (m:=e) (e:=e) (b:=μ) (𝔠:=Set.univ) (Z:=-a) (fun y hy u v => by rw [Matrix.neg_mul,Matrix.mul_neg,ha y hy u v]) (by rwa [norm_neg]) fun F _ => (hc F).neg_left
  obtain ⟨B,h₇,h₈⟩ := Heads.list P hL le_rfl hμ le_rfl h₅ fun _ _ _ => Set.mem_univ _
  rw [zero_add] at h₇ h₈
  have h₉ : turnBy (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))ᴴ (-a) = -turnBy (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))ᴴ a := by rw [turnBy,turnBy,Matrix.mul_neg,Matrix.neg_mul]
  have h₀ : P.load L+2*μ = P.load L+(μ+μ) := by ring
  rw [h₀]
  refine ⟨_,E.arrivals L+(a+-turnBy (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))ᴴ a),h₁.add ((h₃.mono hμ le_rfl le_rfl hD fun _ hF => hF).add (h₇.mono hμ le_rfl hD le_rfl
    fun F hF => ⟨hF,Set.mem_univ _⟩)),fun K hK => ?_,fun hn => ?_⟩
  · refine (h₂ K hK).add (((h₄ K).mono le_rfl hμ le_rfl hD).add ?_)
    rw [← h₉]
    exact h₈ K _ hK (h₆ K)
  · rw [← sub_eq_add_neg a]
    exact E.incoming_near hn L

end RegisterEnds
end Energy

end Kpz.ThermalCorrected
