import MElem

/-!
# The apex cardinal is weakly Mahlo

`Apex.mahlo : Apex a κ L d σ e τ → a ∈ κ ∧ WeaklyMahlo κ`.

`d` and `e` are elementary self-maps of limit levels, they agree on the ordinals below `κ`,
`d` fixes `κ` and `e` moves it up to `L`.  Then `κ` is a limit, it is regular (a least singular
witness would be fixed by both maps, and a monotone cofinal map on it is moved by `e` to a
cofinal map into `L` whose values still lie below `κ`), hence a cardinal, and every club of `κ`
contains a regular uncountable cardinal (`κ` itself belongs to the image of the club under `e`).
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

namespace MMahlo

/-- `f` is a non-decreasing map from `η` to `κ` with unbounded range. -/
def MU (f η κ : V) : Prop :=
  IsFun f η κ ∧ (∀ z, z ∈ η → ∀ z', z' ∈ η → z ⊆ z' → app f z ⊆ app f z') ∧
    ∀ b, b ∈ κ → ∃ z, z ∈ η ∧ b ∈ app f z

/-- The regularity clause of `RegularUncountable`. -/
def Reg (κ : V) : Prop :=
  ∀ a, a ∈ κ → ∀ g, IsFun g a κ → ∃ b, b ∈ κ ∧ ∀ x, x ∈ a → app g x ∈ b

/-- `η` is the least ordinal below `κ` carrying an `MU`-map which is an element of `M`. -/
def LeastMU (M η κ : V) : Prop :=
  Ord η ∧ η ∈ κ ∧ (∃ f, f ∈ M ∧ MU f η κ) ∧ ∀ η', η' ∈ η → ¬ ∃ f, f ∈ M ∧ MU f η' κ

/-- The strict supremum of the values of `g` on `succ z`. -/
def supS (g z : V) : V := un (repl (succ z) (fun z' => succ (app g z')))

theorem mem_supS {g z w : V} :
    w ∈ supS g z ↔ ∃ z', z' ∈ succ z ∧ w ∈ succ (app g z') := by
  have dsg : T₁ (fun z' : V => succ (app g z')) := by definable
  unfold supS
  rw [mem_un]
  constructor
  · rintro ⟨y, hy, hw⟩
    obtain ⟨x, hx, rfl⟩ := (mem_repl dsg).mp hy
    exact ⟨x, hx, hw⟩
  · rintro ⟨x, hx, hw⟩
    exact ⟨_, (mem_repl dsg).mpr ⟨x, hx, rfl⟩, hw⟩

/-- A bound of the values below `z` gives a bound of the values up to `z`. -/
theorem bound_succ {κ η g z b : V} (hκ : IsLimit κ) (hg : IsFun g η κ) (hz : z ∈ η)
    (hb : b ∈ κ) (hbd : ∀ x, x ∈ z → app g x ∈ b) :
    ∃ b', b' ∈ κ ∧ ∀ x, x ∈ succ z → app g x ∈ b' := by
  have hc : app g z ∈ κ := hg.app hz
  have oc : Ord (app g z) := hκ.ord.mem hc
  have ob : Ord b := hκ.ord.mem hb
  rcases oc.mem_or_subset ob with h1 | h1
  · refine ⟨b, hb, ?_⟩
    intro x hx
    rcases mem_succ.mp hx with h2 | h2
    · exact hbd x h2
    · rw [h2]; exact h1
  · refine ⟨succ (app g z), hκ.succ_mem hc, ?_⟩
    intro x hx
    rcases mem_succ.mp hx with h2 | h2
    · exact mem_succ.mpr (.inl (h1 _ (hbd x h2)))
    · rw [h2]; exact self_mem_succ _

/-- An `MU`-map on an ordinal below `κ` witnesses singularity. -/
theorem MU.sing {f η κ : V} (h : MU f η κ) :
    ∀ b, b ∈ κ → ∃ x, x ∈ η ∧ app f x ∉ b := by
  intro b hb
  obtain ⟨z, hz, hbz⟩ := h.2.2 b hb
  exact ⟨z, hz, mem_asymm hbz⟩

/-- The combinatorial lemma: if the regularity clause fails for the limit ordinal `κ`, there is
a least ordinal below `κ` carrying a non-decreasing unbounded map into `κ`. -/
theorem exists_MU {κ : V} (hκ : IsLimit κ) (hn : ¬ Reg κ) :
    ∃ η, Ord η ∧ η ∈ κ ∧ (∃ f, MU f η κ) ∧ ∀ η', η' ∈ η → ¬ ∃ f, MU f η' κ := by
  have oκ : Ord κ := hκ.ord
  have dS : D₁ (fun η : V => η ∈ κ ∧
      ∃ g, IsFun g η κ ∧ ∀ b, b ∈ κ → ∃ x, x ∈ η ∧ app g x ∉ b) := by definable
  have hex : ∃ η : V, Ord η ∧ (η ∈ κ ∧
      ∃ g, IsFun g η κ ∧ ∀ b, b ∈ κ → ∃ x, x ∈ η ∧ app g x ∉ b) := by
    apply Classical.byContradiction
    intro hne
    apply hn
    intro a ha g hg
    apply Classical.byContradiction
    intro hb
    apply hne
    refine ⟨a, oκ.mem ha, ha, g, hg, ?_⟩
    intro b hbκ
    apply Classical.byContradiction
    intro hx
    apply hb
    refine ⟨b, hbκ, ?_⟩
    intro x hxa
    apply Classical.byContradiction
    intro hx2
    exact hx ⟨x, hxa, hx2⟩
  obtain ⟨η, oη, ⟨hηκ, g, hg, hub⟩, hmin⟩ := exists_least_ord dS hex
  -- the values of `g` up to `z` are bounded, by minimality
  have hbd : ∀ z, z ∈ η → ∃ b, b ∈ κ ∧ ∀ x, x ∈ succ z → app g x ∈ b := by
    intro z hz
    have hzκ : z ∈ κ := oκ.mem_trans hηκ hz
    have oz : Ord z := oη.mem hz
    have hr : IsFun (restr g z) z κ :=
      isFun_restr (fun x hx => hg.app (oη.mem_trans hz hx))
    have hns : ∃ b, b ∈ κ ∧ ∀ x, x ∈ z → app g x ∈ b := by
      apply Classical.byContradiction
      intro hc
      have hs : ∀ b, b ∈ κ → ∃ x, x ∈ z ∧ app (restr g z) x ∉ b := by
        intro b hb
        apply Classical.byContradiction
        intro hx
        apply hc
        refine ⟨b, hb, ?_⟩
        intro x hxz
        apply Classical.byContradiction
        intro hx2
        apply hx
        refine ⟨x, hxz, ?_⟩
        rw [app_restr hxz]
        exact hx2
      exact mem_not_self z (hmin z oz ⟨hzκ, restr g z, hr, hs⟩ z hz)
    obtain ⟨b, hb, hbz⟩ := hns
    exact bound_succ hκ hg hz hb hbz
  have dF : T₁ (fun z : V => supS g z) := by
    unfold supS
    definable
  have mem_η : ∀ z, z ∈ η → ∀ x, x ∈ succ z → x ∈ η := by
    intro z hz x hx
    rcases mem_succ.mp hx with h2 | h2
    · exact oη.mem_trans hz h2
    · rw [h2]; exact hz
  have hFord : ∀ z, z ∈ η → Ord (supS g z) := by
    intro z hz
    have dsg : T₁ (fun z' : V => succ (app g z')) := by definable
    unfold supS
    apply ord_un_of_ord_members
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_repl dsg).mp hy
    exact (oκ.mem (hg.app (mem_η z hz x hx))).succ
  have hFκ : ∀ z, z ∈ η → supS g z ∈ κ := by
    intro z hz
    obtain ⟨b, hb, hbz⟩ := hbd z hz
    have ob : Ord b := oκ.mem hb
    refine oκ.subset_mem (hFord z hz) hb ?_
    intro w hw
    obtain ⟨x, hx, hwx⟩ := mem_supS.mp hw
    rcases mem_succ.mp hwx with h2 | h2
    · exact ob.mem_trans (hbz x hx) h2
    · rw [h2]; exact hbz x hx
  have hf : IsFun (graph η (fun z : V => supS g z)) η κ := isFun_graph dF hFκ
  have happ : ∀ z, z ∈ η → app (graph η (fun z : V => supS g z)) z = supS g z :=
    fun z hz => app_graph dF hz
  refine ⟨η, oη, hηκ, ⟨graph η (fun z : V => supS g z), hf, ?_, ?_⟩, ?_⟩
  · intro z hz z' hz' hzz' w hw
    rw [happ z hz] at hw
    rw [happ z' hz']
    obtain ⟨x, hx, hwx⟩ := mem_supS.mp hw
    refine mem_supS.mpr ⟨x, ?_, hwx⟩
    rcases mem_succ.mp hx with h2 | h2
    · exact mem_succ.mpr (.inl (hzz' x h2))
    · rw [h2]
      exact ((oη.mem hz).mem_succ_iff (oη.mem hz')).mpr hzz'
  · intro b hb
    obtain ⟨x, hx, hxb⟩ := hub b hb
    have ob : Ord b := oκ.mem hb
    have ogx : Ord (app g x) := oκ.mem (hg.app hx)
    have hle : b ⊆ app g x := (ogx.not_mem_iff ob).mp hxb
    have hgx : app g x ∈ supS g x := mem_supS.mpr ⟨x, self_mem_succ x, self_mem_succ _⟩
    refine ⟨x, hx, ?_⟩
    rw [happ x hx]
    exact (hFord x hx).subset_mem ob hgx hle
  · rintro η' hη' ⟨f, hf'⟩
    have hη'κ : η' ∈ κ := oκ.mem_trans hηκ hη'
    exact mem_not_self η' (hmin η' (oη.mem hη') ⟨hη'κ, f, hf'.1, hf'.sing⟩ η' hη')

end MMahlo

open MMahlo

private theorem apex_limit {a κ L d σ e τ : V} (h : Apex a κ L d σ e τ) : IsLimit κ := by
  have oκ : Ord κ := h.ordκ
  rcases oκ.cases with h0 | ⟨z, oz, hs⟩ | hl
  · exact (neEmpty_of_mem h.νκ h0).elim
  · exfalso
    have hzκ : z ∈ κ := hs ▸ self_mem_succ z
    have hτ' : IsLimit τ := h.hτ
    have hσ' : IsLimit σ := h.hσ
    have zτ : z ∈ Vof τ := (Vof_lim_ord hτ' oz).mpr (hτ'.ord.mem_trans h.κτ hzκ)
    have zσ : z ∈ Vof σ := (Vof_lim_ord hσ' oz).mpr (hσ'.ord.mem_trans h.κσ hzκ)
    have e1 : app e κ = succ (app e z) := by
      rw [hs]
      exact Elementary.map_succ hτ' h.ee zτ
    have e2 : app d κ = succ (app d z) := by
      rw [hs]
      exact Elementary.map_succ hσ' h.ed zσ
    have e3 : L = κ := by
      rw [← h.eκ, e1, ← h.agree z hzκ, ← e2, h.dκ]
    exact mem_not_self κ (e3 ▸ h.κL)
  · exact hl

private theorem apex_reg {a κ L d σ e τ : V} (h : Apex a κ L d σ e τ) (hκ : IsLimit κ) :
    Reg κ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨η, oη, hηκ, ⟨f₀, hf₀⟩, hmin⟩ := exists_MU hκ hn
  have hσ' : IsLimit σ := h.hσ
  have hτ' : IsLimit τ := h.hτ
  have oκ : Ord κ := h.ordκ
  have κVσ : κ ∈ Vof σ := (Vof_lim_ord hσ' oκ).mpr h.κσ
  have κVτ : κ ∈ Vof τ := (Vof_lim_ord hτ' oκ).mpr h.κτ
  have ησ : η ∈ σ := hσ'.ord.mem_trans h.κσ hηκ
  have ητ : η ∈ τ := hτ'.ord.mem_trans h.κτ hηκ
  have ηVσ : η ∈ Vof σ := (Vof_lim_ord hσ' oη).mpr ησ
  have ηVτ : η ∈ Vof τ := (Vof_lim_ord hτ' oη).mpr ητ
  -- `η` is definable from `κ` inside `Vof σ`, hence fixed by `d`
  have dP : RD₂ (Vof σ) (fun η κ : V => LeastMU (Vof σ) η κ) := by vdef
  have hP : LeastMU (Vof σ) η κ :=
    ⟨oη, hηκ, ⟨f₀, Vof_lim_fun hσ' hf₀.1 ηVσ κVσ, hf₀⟩,
      fun η' hη' ⟨f, _, hf⟩ => hmin η' hη' ⟨f, hf⟩⟩
  have hP' : LeastMU (Vof σ) (app d η) (app d κ) :=
    (h.ed.transfer₂ (p := fun η κ : V => LeastMU (Vof σ) η κ) @dP ηVσ κVσ).mp hP
  rw [h.dκ] at hP'
  have hdη : app d η = η := by
    rcases oη.trichotomy hP'.1 with h1 | h1 | h1
    · exact (hP'.2.2.2 η h1 hP.2.2.1).elim
    · exact h1.symm
    · exact (hP.2.2.2 _ h1 hP'.2.2.1).elim
  have heη : app e η = η := (h.agree η hηκ).symm.trans hdη
  -- move the cofinal map along `e`
  have f₀Vτ : f₀ ∈ Vof τ := Vof_lim_fun hτ' hf₀.1 ηVτ κVτ
  have dM : RD₃ (Vof τ) (fun f η κ : V => MU f η κ) := by vdef
  have hM : MU (app e f₀) (app e η) (app e κ) :=
    (h.ee.transfer₃ (p := fun f η κ : V => MU f η κ) @dM f₀Vτ ηVτ κVτ).mp hf₀
  rw [heη, h.eκ] at hM
  obtain ⟨z, hz, hκz⟩ := hM.2.2 κ h.κL
  have oz : Ord z := oη.mem hz
  have zτ : z ∈ τ := hτ'.ord.mem_trans ητ hz
  have zVτ : z ∈ Vof τ := (Vof_lim_ord hτ' oz).mpr zτ
  have hle : z ⊆ app e z := Elementary.ord_le hτ' h.ee zτ
  have hez : app e z ∈ η := heη ▸ (Elementary.mem_iff h.ee zVτ ηVτ).mp hz
  have hmono : app (app e f₀) z ⊆ app (app e f₀) (app e z) := hM.2.1 z hz (app e z) hez hle
  have hmap : app e (app f₀ z) = app (app e f₀) (app e z) :=
    Elementary.map_app hτ' h.ee f₀Vτ zVτ
  have hfz : app f₀ z ∈ κ := hf₀.1.app hz
  have hd : app d (app f₀ z) ∈ κ := Elementary.lt_of_fixed hσ' h.ed h.κσ h.dκ hfz
  have hκw : κ ∈ app d (app f₀ z) := by
    rw [h.agree _ hfz, hmap]
    exact hmono κ hκz
  exact mem_asymm hκw hd

private theorem apex_regular {a κ L d σ e τ : V} (h : Apex a κ L d σ e τ) :
    RegularUncountable κ := by
  have hκ : IsLimit κ := apex_limit h
  have oκ : Ord κ := h.ordκ
  have hreg : Reg κ := apex_reg h hκ
  refine ⟨⟨oκ, ?_⟩, ?_, ?_, hreg⟩
  · rintro x hx g ⟨hg, hon⟩
    obtain ⟨b, hb, hbd⟩ := hreg x hx g hg
    obtain ⟨x', hx', hgb⟩ := hon b hb
    exact mem_not_self b (hgb ▸ hbd x' hx')
  · exact oκ.subset_mem isLimit_omega.ord h.νκ (isLimit_nextLim h.orda).omega_subset
  · intro x hx
    exact ⟨succ x, hκ.succ_mem hx, self_mem_succ x⟩

theorem Apex.mahlo {a κ L d σ e τ : V} (h : Apex a κ L d σ e τ) : a ∈ κ ∧ WeaklyMahlo κ := by
  have oκ : Ord κ := h.ordκ
  have hτ' : IsLimit τ := h.hτ
  have hσ' : IsLimit σ := h.hσ
  have hru : RegularUncountable κ := apex_regular h
  have κVτ : κ ∈ Vof τ := (Vof_lim_ord hτ' oκ).mpr h.κτ
  refine ⟨oκ.mem_trans h.νκ (self_mem_nextLim h.orda), hru, ?_⟩
  intro S hS
  have SVτ : S ∈ Vof τ := Vof_sub_mem κVτ hS.1
  have dC : RD₂ (Vof τ) (fun κ S : V => ClubAt κ S) := by vdef
  have hC : ClubAt (app e κ) (app e S) :=
    (h.ee.transfer₂ (p := fun κ S : V => ClubAt κ S) @dC κVτ SVτ).mp hS
  rw [h.eκ] at hC
  have hub : Unbounded κ (cap (app e S) κ) := by
    intro ξ hξ
    obtain ⟨y, hyS, hξy⟩ := hS.2.1 ξ hξ
    have hyκ : y ∈ κ := hS.1 y hyS
    have oy : Ord y := oκ.mem hyκ
    have yτ : y ∈ τ := hτ'.ord.mem_trans h.κτ hyκ
    have yVτ : y ∈ Vof τ := (Vof_lim_ord hτ' oy).mpr yτ
    have h1 : app e y ∈ app e S := (Elementary.mem_iff h.ee yVτ SVτ).mp hyS
    have h2 : app e y ∈ κ := by
      rw [← h.agree y hyκ]
      exact Elementary.lt_of_fixed hσ' h.ed h.κσ h.dκ hyκ
    exact ⟨app e y, mem_cap.mpr ⟨h1, h2⟩, Elementary.ord_le hτ' h.ee yτ ξ hξy⟩
  have hκS : κ ∈ app e S := hC.2.2 κ h.κL (neEmpty_of_mem h.νκ) hub
  have hωτ : omega V ∈ τ := hτ'.ord.mem_trans h.κτ hru.2.1
  have dQ : RD₁ (Vof τ) (fun S : V => ∃ ρ, ρ ∈ Vof τ ∧ ρ ∈ S ∧ RegularUncountable ρ) := by
    vdef
  have hQ : ∃ ρ, ρ ∈ Vof τ ∧ ρ ∈ S ∧ RegularUncountable ρ :=
    (h.ee.transfer₁ (p := fun S : V => ∃ ρ, ρ ∈ Vof τ ∧ ρ ∈ S ∧ RegularUncountable ρ)
      @dQ SVτ).mpr ⟨κ, κVτ, hκS, hru⟩
  obtain ⟨ρ, _, hρS, hρ⟩ := hQ
  exact ⟨ρ, hρS, hρ⟩

end
end Bk
