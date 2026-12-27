import MElem

/-!
# From a candidate to the apex situation

`apex_of_cand`: if the class `C` is good, has the two-parameter fixing property above `a`, and some
candidate (fork) exists, then a candidate with least upper value `L = app e x` is an apex:
`d` fixes `x` (Claim 1) and `d`, `e` agree on the ordinals below `x` (Claim 2).
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

namespace MApex

variable {C : V → V → Prop} {a d σ e τ x β m m' t : V}

/-- An ordinal which is an element of an ordinal level index is an element of the level. -/
theorem mem_Vof_of_mem (hβ : Ord β) (h : x ∈ β) : x ∈ Vof β := ord_subset_Vof hβ x h

/-- `m` is the least critical point of a class map of height `G x` fixing `a` and `x`. -/
def LeastCrit (C : V → V → Prop) (m a x : V) : Prop :=
  Ord m ∧ (∃ t, C (G x) t ∧ app t a = a ∧ app t x = x ∧ CriticalAt t m) ∧
  ∀ m', m' ∈ m → ¬ ∃ t, C (G x) t ∧ app t a = a ∧ app t x = x ∧ CriticalAt t m'

/-- The same statement, relativised to the limit level `Vof β`. -/
def Phi (C : V → V → Prop) (β m a x : V) : Prop :=
  Ord m ∧ (∃ t, t ∈ Vof β ∧ ∃ γ, γ ∈ Vof β ∧ IsG γ x ∧ C γ t ∧ app t a = a ∧ app t x = x ∧
    CriticalAt t m) ∧
  ∀ m', m' ∈ m → ¬ ∃ t, t ∈ Vof β ∧ ∃ γ, γ ∈ Vof β ∧ IsG γ x ∧ C γ t ∧ app t a = a ∧
    app t x = x ∧ CriticalAt t m'

theorem Phi_rd (hC : GoodClass C) (hβ : IsLimit β) :
    RD₃ (Vof β) (fun m a x : V => Phi C β m a x) := by
  have hl : RD₂ (Vof β) C := hC.loc β hβ
  vdef

theorem Phi_transfer {j : V} (hC : GoodClass C) (hβ : IsLimit β) (ej : Elementary (Vof β) j)
    (hm : m ∈ Vof β) (ha : a ∈ Vof β) (hx : x ∈ Vof β) (h : Phi C β m a x) :
    Phi C β (app j m) (app j a) (app j x) :=
  (ej.transfer₃ (p := fun m a x : V => Phi C β m a x) (Phi_rd hC hβ) hm ha hx).mp h

theorem Phi_iff (hC : GoodClass C) (hβ : IsLimit β) (hx : Ord x) (hG : G x ∈ β) :
    Phi C β m a x ↔ LeastCrit C m a x := by
  have key : ∀ m' : V, (∃ t, t ∈ Vof β ∧ ∃ γ, γ ∈ Vof β ∧ IsG γ x ∧ C γ t ∧ app t a = a ∧
      app t x = x ∧ CriticalAt t m') ↔
      ∃ t, C (G x) t ∧ app t a = a ∧ app t x = x ∧ CriticalAt t m' := by
    intro m'
    constructor
    · rintro ⟨t, _, γ, _, ⟨_, rfl⟩, h⟩
      exact ⟨t, h⟩
    · rintro ⟨t, h⟩
      exact ⟨t, hC.mem_Vof hβ h.1 hG, G x, mem_Vof_of_mem hβ.ord hG, ⟨hx, rfl⟩, h⟩
  unfold Phi LeastCrit
  constructor
  · rintro ⟨om, h1, h2⟩
    exact ⟨om, (key m).mp h1, fun m' hm' h => h2 m' hm' ((key m').mpr h)⟩
  · rintro ⟨om, h1, h2⟩
    exact ⟨om, (key m).mpr h1, fun m' hm' h => h2 m' hm' ((key m').mp h)⟩

theorem LeastCrit.unique (h1 : LeastCrit C m a x) (h2 : LeastCrit C m' a x) : m = m' := by
  rcases Ord.trichotomy h1.1 h2.1 with h | h | h
  · exact (h2.2.2 m h h1.2.1).elim
  · exact h
  · exact (h1.2.2 m' h h2.2.1).elim

/-- From `FP2`: the least critical point exists and lies below `a`. -/
theorem exists_leastCrit (hC : GoodClass C) (hfp : FP2 C a) (hx : Ord x) (hax : a ∈ x) :
    ∃ m, m ∈ a ∧ LeastCrit C m a x := by
  have hdf : D₂ C := hC.df
  have dp : D₁ (fun m : V => ∃ t, C (G x) t ∧ app t a = a ∧ app t x = x ∧ CriticalAt t m) := by
    definable
  obtain ⟨t0, _, _, hCt, hta, htx, c, hca, hc⟩ := hfp x hx hax
  have oa : Ord a := hx.mem hax
  obtain ⟨om, hm, hmin⟩ := least_spec
    (p := fun m : V => ∃ t, C (G x) t ∧ app t a = a ∧ app t x = x ∧ CriticalAt t m) dp
    ⟨c, hc.1, t0, hCt, hta, htx, hc⟩
  refine ⟨_, Ord.subset_mem oa om hca (hmin c hc.1 ⟨t0, hCt, hta, htx, hc⟩), om, hm, ?_⟩
  intro m' hm' h
  exact mem_not_self m' (hmin m' (om.mem hm') h m' hm')

/-- If `d` and `e` agree on `Vof ν` (`ν` a limit below both heights) and `t` maps the levels below
`ν` into levels below `ν`, then `app d t` and `app e t` agree on `Vof ν`. -/
theorem agree_lift {ν : V} (hσ : IsLimit σ) (hτ : IsLimit τ) (ed : Elementary (Vof σ) d)
    (ee : Elementary (Vof τ) e) (hν : IsLimit ν) (hνσ : ν ∈ σ) (hντ : ν ∈ τ)
    (hag : ∀ z, z ∈ Vof ν → app d z = app e z) (htσ : t ∈ Vof σ) (htτ : t ∈ Vof τ)
    (hmap : ∀ ξ, ξ ∈ ν → ∃ ξ', ξ' ∈ ν ∧ ∀ z, z ∈ Vof ξ → app t z ∈ Vof ξ') :
    ∀ z, z ∈ Vof ν → app (app d t) z = app (app e t) z := by
  intro z hz
  obtain ⟨ξ, hξ, hzξ⟩ := (Vof_limit hν).mp hz
  obtain ⟨ξ', hξ', hm⟩ := hmap ξ hξ
  have oν := hν.ord
  have hfun : IsFun (restr t (Vof ξ)) (Vof ξ) (Vof ξ') := isFun_restr hm
  have hWν : Vof ξ ∈ Vof ν := Vof_mem_Vof oν hξ
  have hrν : restr t (Vof ξ) ∈ Vof ν := Vof_lim_fun hν hfun hWν (Vof_mem_Vof oν hξ')
  have hreq : app d (restr t (Vof ξ)) = app e (restr t (Vof ξ)) := hag _ hrν
  have hP : ∀ z, z ∈ Vof ξ → app (restr t (Vof ξ)) z = app t z := fun z hz => app_restr hz
  -- along `d`
  have side : ∀ {σ d : V}, IsLimit σ → Elementary (Vof σ) d → ν ∈ σ → t ∈ Vof σ →
      app (app d (restr t (Vof ξ))) z = app (app d t) z := by
    intro σ d hσ ed hνσ htσ
    have oσ := hσ.ord
    have hsub : Vof ν ⊆ Vof σ := Vof_mono oσ oν (oσ.mem_subset hνσ)
    have hξσ : ξ ∈ σ := oσ.mem_trans hνσ hξ
    have h := (ed.transfer₃ (p := fun r W t : V => ∀ z, z ∈ W → app r z = app t z) (by vdef)
      (hsub _ hrν) (hsub _ hWν) htσ).mp hP
    rw [ed.map_Vof hσ (mem_Vof_of_mem oσ hξσ)] at h
    have hξ2 : app d ξ ∈ σ := ed.ord_mem hσ hξσ
    exact h z (Vof_mono (oσ.mem hξ2) (oσ.mem hξσ) (ed.ord_le hσ hξσ) z hzξ)
  rw [← side hσ ed hνσ htσ, ← side hτ ee hντ htτ, hreq]

/-- Basic facts about a candidate. -/
theorem cand_basic (hC : GoodClass C) (hc : Cand C a d σ e τ x) :
    IsLimit σ ∧ IsLimit τ ∧ Elementary (Vof σ) d ∧ Elementary (Vof τ) e ∧
    app d x ∈ σ ∧ app e x ∈ τ ∧ Ord (app d x) ∧ Ord (app e x) ∧ x ⊆ app d x := by
  obtain ⟨hCd, hCe, _, _, _, _, _, _, _, hxσ, hxτ, _, _, _⟩ := hc
  have hσ := hC.lim hCd
  have hτ := hC.lim hCe
  have ed := hC.elem hCd
  have ee := hC.elem hCe
  have h1 : app d x ∈ σ := ed.ord_mem hσ hxσ
  have h2 : app e x ∈ τ := ee.ord_mem hτ hxτ
  exact ⟨hσ, hτ, ed, ee, h1, h2, hσ.ord.mem h1, hτ.ord.mem h2, ed.ord_le hσ hxσ⟩

/-- **Claim 1.** In a candidate with minimal upper value, `d` fixes `x`. -/
theorem claim1 (hC : GoodClass C) (ha : Ord a) (hfp : FP2 C a) (hc : Cand C a d σ e τ x)
    (hmin : ∀ d' σ' e' τ' x' : V, Cand C a d' σ' e' τ' x' → app e' x' ∉ app e x) :
    app d x = x := by
  obtain ⟨hσ, hτ, ed, ee, hκσ, hLτ, oκ, oL, hxκ'⟩ := cand_basic hC hc
  obtain ⟨hCd, hCe, hda, hea, _, _, hag, hx, hνx, hxσ, hxτ, hκL, hGd, hGe⟩ := hc
  apply Classical.byContradiction
  intro hne
  have oσ := hσ.ord
  have oτ := hτ.ord
  have hν : IsLimit (nextLim a) := isLimit_nextLim ha
  have oν := hν.ord
  have haν : a ∈ nextLim a := self_mem_nextLim ha
  have hax : a ∈ x := hx.mem_trans hνx haν
  have hxκ : x ∈ app d x := Ord.mem_of_subset_ne hx oκ hxκ' (Ne.symm hne)
  have hxL : x ∈ app e x := oL.mem_trans hκL hxκ
  -- step 1
  have hGxσ : G x ∈ σ := hGd _ (G_mem_G oκ hxκ)
  have hGxτ : G x ∈ τ := hGe _ (G_mem_G oL hxL)
  obtain ⟨hGκσ, hdG⟩ := ed.map_G hσ hxσ hGxσ
  obtain ⟨hGLτ, heG⟩ := ee.map_G hτ hxτ hGxτ
  -- step 2
  obtain ⟨m, hma, hleast⟩ := exists_leastCrit hC hfp hx hax
  obtain ⟨om, ⟨t, hCt, hta, htx, hcm⟩, _⟩ := id hleast
  -- step 3
  have htσ : t ∈ Vof σ := hC.mem_Vof hσ hCt hGxσ
  have htτ : t ∈ Vof τ := hC.mem_Vof hτ hCt hGxτ
  have haσ : a ∈ Vof σ := mem_Vof_of_mem oσ (oσ.mem_trans hxσ hax)
  have haτ : a ∈ Vof τ := mem_Vof_of_mem oτ (oτ.mem_trans hxτ hax)
  have hxVσ : x ∈ Vof σ := mem_Vof_of_mem oσ hxσ
  have hxVτ : x ∈ Vof τ := mem_Vof_of_mem oτ hxτ
  have hmσ : m ∈ Vof σ := mem_Vof_of_mem oσ (oσ.mem_trans (oσ.mem_trans hxσ hax) hma)
  have hmτ : m ∈ Vof τ := mem_Vof_of_mem oτ (oτ.mem_trans (oτ.mem_trans hxτ hax) hma)
  have hCq : C (G (app d x)) (app d t) := by
    have h := (hC.transfer hσ ed hGxσ htσ).mp hCt
    rw [hdG] at h
    exact h
  have hCp : C (G (app e x)) (app e t) := by
    have h := (hC.transfer hτ ee hGxτ htτ).mp hCt
    rw [heG] at h
    exact h
  have hqa : app (app d t) a = a := by
    have h := ed.map_app hσ htσ haσ
    rw [hta, hda] at h
    exact h.symm
  have hqκ : app (app d t) (app d x) = app d x := by
    have h := ed.map_app hσ htσ hxVσ
    rw [htx] at h
    exact h.symm
  have hpa : app (app e t) a = a := by
    have h := ee.map_app hτ htτ haτ
    rw [hta, hea] at h
    exact h.symm
  have hpL : app (app e t) (app e x) = app e x := by
    have h := ee.map_app hτ htτ hxVτ
    rw [htx] at h
    exact h.symm
  have hcq : CriticalAt (app d t) (app d m) := (ed.crit_iff hσ htσ hmσ).mp hcm
  have hcp : CriticalAt (app e t) (app e m) := (ee.crit_iff hτ htτ hmτ).mp hcm
  have hmm : app d m = app e m := hag m (mem_Vof_of_mem oν (oν.mem_trans haν hma))
  have hm'a : app d m ∈ a := by
    have h := (ed.mem_iff hmσ haσ).mp hma
    rw [hda] at h
    exact h
  have hagree : ∀ z, z ∈ Vof (nextLim a) → app (app d t) z = app (app e t) z := by
    have hGx : IsLimit (G x) := G_isLimit hx
    have oGx := hGx.ord
    have et : Elementary (Vof (G x)) t := hC.elem hCt
    have hνG : nextLim a ∈ G x := oGx.mem_trans (self_mem_G hx) hνx
    have haG : a ∈ G x := oGx.mem_trans hνG haν
    have hfix : app t (nextLim a) = nextLim a := by
      have h := et.map_nextLim hGx haG hνG
      rw [hta] at h
      exact h
    apply agree_lift hσ hτ ed ee hν (oσ.mem_trans hxσ hνx) (oτ.mem_trans hxτ hνx) hag htσ htτ
    intro ξ hξ
    refine ⟨app t ξ, et.lt_of_fixed hGx hνG hfix hξ, ?_⟩
    intro z hz
    have hξG : ξ ∈ G x := oGx.mem_trans hνG hξ
    have hVξ : Vof ξ ∈ Vof (G x) := Vof_mem_Vof oGx hξG
    have h := (et.mem_iff (Vof_trans _ _ hVξ z hz) hVξ).mp hz
    rw [et.map_Vof hGx (mem_Vof_of_mem oGx hξG)] at h
    exact h
  -- step 4
  have hΦ : Phi C σ (app d m) a (app d x) := by
    have h := Phi_transfer hC hσ ed hmσ haσ hxVσ ((Phi_iff hC hσ hx hGxσ).mpr hleast)
    rw [hda] at h
    exact h
  have hleast' : LeastCrit C (app d m) a (app d x) := (Phi_iff hC hσ oκ hGκσ).mp hΦ
  have hGL : IsLimit (G (app e x)) := G_isLimit oL
  have oGL := hGL.ord
  have ep : Elementary (Vof (G (app e x))) (app e t) := hC.elem hCp
  have hLG : app e x ∈ G (app e x) := self_mem_G oL
  have hκG : app d x ∈ G (app e x) := oGL.mem_trans hLG hκL
  have hκV : app d x ∈ Vof (G (app e x)) := mem_Vof_of_mem oGL hκG
  have hxG : x ∈ G (app e x) := oGL.mem_trans hκG hxκ
  have haV : a ∈ Vof (G (app e x)) := mem_Vof_of_mem oGL (oGL.mem_trans hxG hax)
  have hm'V : app d m ∈ Vof (G (app e x)) :=
    mem_Vof_of_mem oGL (oGL.mem_trans (oGL.mem_trans hxG hax) hm'a)
  by_cases hfix : app (app e t) (app d x) = app d x
  · have hΦ2 : Phi C (G (app e x)) (app d m) a (app d x) :=
      (Phi_iff hC hGL oκ (G_mem_G oL hκL)).mpr hleast'
    have h := Phi_transfer hC hGL ep hm'V haV hκV hΦ2
    rw [hpa, hfix] at h
    have h2 : LeastCrit C (app (app e t) (app d m)) a (app d x) :=
      (Phi_iff hC hGL oκ (G_mem_G oL hκL)).mp h
    have h3 : app (app e t) (app d m) = app d m := h2.unique hleast'
    rw [hmm] at h3
    exact hcp.2.1 h3
  · have opκ : Ord (app (app e t) (app d x)) := oGL.mem (ep.ord_mem hGL hκG)
    have hlt : app d x ∈ app (app e t) (app d x) :=
      Ord.mem_of_subset_ne oκ opκ (ep.ord_le hGL hκG) (Ne.symm hfix)
    have hup : app (app e t) (app d x) ∈ app e x := by
      have h := (ep.mem_iff hκV (mem_Vof_of_mem oGL hLG)).mp hκL
      rw [hpL] at h
      exact h
    have hcand : Cand C a (app d t) (G (app d x)) (app e t) (G (app e x)) (app d x) := by
      refine ⟨hCq, hCp, hqa, hpa, ⟨_, hm'a, hcq⟩, ⟨_, hmm ▸ hm'a, hcp⟩, hagree, oκ,
        oκ.mem_trans hxκ hνx, self_mem_G oκ, hκG, ?_, ?_, ?_⟩
      · rw [hqκ]
        exact hlt
      · rw [hqκ]
        exact subset_refl' _
      · exact G_mono opκ oL (oL.mem_subset hup)
    exact hmin _ _ _ _ _ hcand hup

/-- **Claim 2.** In a candidate with minimal upper value in which `d` fixes `x`, the two maps agree
on the ordinals below `x`. -/
theorem claim2 (hC : GoodClass C) (ha : Ord a) (hc : Cand C a d σ e τ x)
    (hmin : ∀ d' σ' e' τ' x' : V, Cand C a d' σ' e' τ' x' → app e' x' ∉ app e x)
    (hdx : app d x = x) : ∀ i, i ∈ x → app d i = app e i := by
  obtain ⟨hσ, hτ, ed, ee, _, _, _, oL, _⟩ := cand_basic hC hc
  obtain ⟨hCd, hCe, hda, hea, hcd, hce, hag, hx, hνx, hxσ, hxτ, hκL, hGd, hGe⟩ := hc
  intro i hi
  apply Classical.byContradiction
  intro hne
  have oσ := hσ.ord
  have oτ := hτ.ord
  have hν : IsLimit (nextLim a) := isLimit_nextLim ha
  have oν := hν.ord
  have haν : a ∈ nextLim a := self_mem_nextLim ha
  have oi : Ord i := hx.mem hi
  have hiσ : i ∈ σ := oσ.mem_trans hxσ hi
  have hiτ : i ∈ τ := oτ.mem_trans hxτ hi
  have odi : Ord (app d i) := oσ.mem (ed.ord_mem hσ hiσ)
  have oei : Ord (app e i) := oτ.mem (ee.ord_mem hτ hiτ)
  have hνσ : nextLim a ∈ σ := oσ.mem_trans hxσ hνx
  have hντ : nextLim a ∈ τ := oτ.mem_trans hxτ hνx
  have hνi : nextLim a ∈ i := by
    rcases Ord.mem_or_subset oν oi with h | h
    · exact h
    · exfalso
      rcases (Ord.subset_iff oi oν).mp h with h | h
      · exact hne (hag i (mem_Vof_of_mem oν h))
      · apply hne
        rw [h]
        have h1 := ed.map_nextLim hσ (oσ.mem_trans hνσ haν) hνσ
        have h2 := ee.map_nextLim hτ (oτ.mem_trans hντ haν) hντ
        rw [hda] at h1
        rw [hea] at h2
        rw [h1, h2]
  have hdi : app d i ∈ x := by
    have h := (ed.mem_iff (mem_Vof_of_mem oσ hiσ) (mem_Vof_of_mem oσ hxσ)).mp hi
    rw [hdx] at h
    exact h
  have hei : app e i ∈ app e x :=
    (ee.mem_iff (mem_Vof_of_mem oτ hiτ) (mem_Vof_of_mem oτ hxτ)).mp hi
  have roomd : G (app d i) ⊆ σ := by
    intro z hz
    apply hGd
    rw [hdx]
    exact G_mono odi hx (hx.mem_subset hdi) z hz
  have roome : G (app e i) ⊆ τ := fun z hz => hGe z (G_mono oei oL (oL.mem_subset hei) z hz)
  rcases Ord.trichotomy odi oei with h | h | h
  · exact hmin d σ e τ i
      ⟨hCd, hCe, hda, hea, hcd, hce, hag, oi, hνi, hiσ, hiτ, h, roomd, roome⟩ hei
  · exact hne h
  · refine hmin e τ d σ i
      ⟨hCe, hCd, hea, hda, hce, hcd, fun z hz => (hag z hz).symm, oi, hνi, hiτ, hiσ, h, roome,
        roomd⟩ ?_
    rw [hdx] at hκL
    exact oL.mem_trans hκL hdi

end MApex

open MApex in
theorem apex_of_cand {C : V → V → Prop} {a : V} (hC : GoodClass C) (ha : Ord a) (hfp : FP2 C a)
    (h : ∃ d σ e τ x : V, Cand C a d σ e τ x) : ∃ κ L d σ e τ : V, Apex a κ L d σ e τ := by
  have hdf : D₂ C := hC.df
  have dp : D₁ (fun L : V => ∃ d σ e τ x, Cand C a d σ e τ x ∧ app e x = L) := by definable
  obtain ⟨d0, σ0, e0, τ0, x0, h0⟩ := h
  obtain ⟨_, ⟨d, σ, e, τ, x, hc, hL⟩, hleast⟩ := least_spec
    (p := fun L : V => ∃ d σ e τ x, Cand C a d σ e τ x ∧ app e x = L) dp
    ⟨app e0 x0, (cand_basic hC h0).2.2.2.2.2.2.2.1, d0, σ0, e0, τ0, x0, h0, rfl⟩
  have hmin : ∀ d' σ' e' τ' x' : V, Cand C a d' σ' e' τ' x' → app e' x' ∉ app e x := by
    intro d' σ' e' τ' x' hc' hin
    have hsub := hleast (app e' x') (cand_basic hC hc').2.2.2.2.2.2.2.1 ⟨d', σ', e', τ', x', hc', rfl⟩
    rw [← hL] at hsub
    exact mem_not_self _ (hsub _ hin)
  have hdx : app d x = x := claim1 hC ha hfp hc hmin
  have hag := claim2 hC ha hc hmin hdx
  obtain ⟨hσ, hτ, ed, ee, _, hLτ, _, _, _⟩ := cand_basic hC hc
  obtain ⟨_, _, _, _, _, _, _, hx, hνx, hxσ, hxτ, hκL, _, _⟩ := hc
  rw [hdx] at hκL
  exact ⟨x, app e x, d, σ, e, τ, ha, hσ, hτ, ed, ee, hx, hνx, hxσ, hxτ, hdx, rfl, hκL, hag⟩

end
end Bk
