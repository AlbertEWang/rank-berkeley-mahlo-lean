import MElem

/-!
# Internal elementarity is a good class, closed under restriction

`CInt γ t := IsLimit γ ∧ IElem (Vof γ) t`.

* `CInt_good : GoodClass CInt` — the only non-trivial field is `loc`: inside a limit level
  `Vof β` the class is definable without parameters.  If `omega V ∉ β` there is no limit
  ordinal in `Vof β`; otherwise the satisfaction graph of every `Vof γ`, `γ ∈ Vof β`, is an
  element of `Vof β` and is characterised there by the (bounded) Tarski clauses `SatClause`.
* `CInt_restr : RestrClosed CInt` — satisfaction in a lower level `Vof γ` is definable in
  `Vof β`, hence preserved by `j`; `j` fixes `Vof γ` and all formula codes, and maps an
  assignment `s` to `j ∘ s`.

The rules `num_rdf`, `cEq_rdf … cAll_rdf`, `comp_rdf`, `upd_rdf`, `Form_rdf` extend the
relativised calculus of `MRelLib` (ground set `Vof β`, `β` a limit ordinal; the last three need
`omega V ∈ β`).
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V] {β : V} {Γ : Ctx V}

/-! ## Membership in limit levels -/

namespace MInternal

/-- A set of a transitive set is determined by its elements in that set. -/
theorem rel_ext {M y c : V} (hM : TransSet M) (hy : y ∈ M) (hc : c ∈ M) {q : V → Prop}
    (hq : ∀ z, z ∈ c ↔ q z) : (∀ z, z ∈ M → (z ∈ y ↔ q z)) ↔ y = c := by
  constructor
  · intro h
    apply ext
    intro z
    constructor
    · intro hz
      exact (hq z).mpr ((h z (hM y hy z hz)).mp hz)
    · intro hz
      exact (h z (hM c hc z hz)).mpr ((hq z).mp hz)
  · rintro rfl z _
    exact hq z

theorem nonempty_of_mem_Vof {γ x : V} (hx : x ∈ Vof γ) : γ ≠ ∅ := by
  rintro rfl
  rw [Vof_empty] at hx
  exact not_mem_empty x hx

theorem comp_mem_Vof (hβ : IsLimit β) (hω : omega V ∈ β) {j s : V} (hj : j ∈ Vof β) :
    comp j s ∈ Vof β := by
  obtain ⟨γ, hγ, hjγ⟩ := (Vof_limit hβ).mp hj
  have oγ : Ord γ := hβ.ord.mem hγ
  exact Vof_lim_fun hβ
    (isFun_graph (defCompFn j s) (fun n _ => app_mem_Vof oγ (nonempty_of_mem_Vof hjγ) hjγ))
    (Vof_lim_omega hβ hω) (Vof_mem_Vof hβ.ord hγ)

theorem upd_mem_Vof (hβ : IsLimit β) (hω : omega V ∈ β) {s i x : V} (hs : s ∈ Vof β)
    (hx : x ∈ Vof β) : upd s i x ∈ Vof β := by
  obtain ⟨γ, hγ, hsγ, hxγ⟩ := Vof_lim_common hβ hs hx
  have oγ : Ord γ := hβ.ord.mem hγ
  refine Vof_lim_fun hβ (isFun_graph (defUpdFn s i x) (fun n _ => ?_))
    (Vof_lim_omega hβ hω) (Vof_mem_Vof hβ.ord hγ)
  by_cases h : n = i
  · rw [ifSet_pos h]; exact hxγ
  · rw [ifSet_neg h]; exact app_mem_Vof oγ (nonempty_of_mem_Vof hsγ) hsγ

theorem Form_subset_Vof_omega : Form V ⊆ Vof (omega V) := by
  have hl : IsLimit (omega V) := isLimit_omega
  have nat : ∀ i : V, i ∈ omega V → i ∈ Vof (omega V) := fun i hi => ord_subset_Vof ord_omega i hi
  have e : (∅ : V) ∈ Vof (omega V) := nat _ empty_mem_omega
  have nm : ∀ n : Nat, (num n : V) ∈ Vof (omega V) := fun n => nat _ (num_mem_omega n)
  apply Form_subset_of_closed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    exact Vof_lim_op hl e (Vof_lim_op hl (nat i hi) (nat j hj))
  · intro i hi j hj
    exact Vof_lim_op hl (nm 1) (Vof_lim_op hl (nat i hi) (nat j hj))
  · intro a ha
    exact Vof_lim_op hl (nm 2) ha
  · intro a ha b hb
    exact Vof_lim_op hl (nm 3) (Vof_lim_op hl ha hb)
  · intro i hi a ha
    exact Vof_lim_op hl (nm 4) (Vof_lim_op hl (nat i hi) ha)

theorem Form_mem_Vof (hβ : IsLimit β) (hω : omega V ∈ β) : Form V ∈ Vof β :=
  Vof_lim_of_subset hβ hω Form_subset_Vof_omega

theorem Form_subset_Vof (hβ : IsLimit β) (hω : omega V ∈ β) : Form V ⊆ Vof β :=
  Vof_trans β _ (Form_mem_Vof hβ hω)

end MInternal

open MInternal

/-! ## Rules of the relativised calculus -/

theorem num_rdf (hβ : IsLimit β) (n : Nat) : RT (Vof β) Γ (fun _ => (num n : V)) := by
  induction n with
  | zero => exact empty_rdf hβ
  | succ n ih => exact succ_rdf hβ ih

section
variable {u v w : Γ.I → V}

theorem cEq_rdf (hβ : IsLimit β) (hu : RT (Vof β) Γ u) (hv : RT (Vof β) Γ v) :
    RT (Vof β) Γ (fun i => cEq (u i) (v i)) :=
  op_rdf hβ (empty_rdf hβ) (op_rdf hβ hu hv)

theorem cMem_rdf (hβ : IsLimit β) (hu : RT (Vof β) Γ u) (hv : RT (Vof β) Γ v) :
    RT (Vof β) Γ (fun i => cMem (u i) (v i)) :=
  op_rdf hβ (num_rdf hβ 1) (op_rdf hβ hu hv)

theorem cNeg_rdf (hβ : IsLimit β) (hu : RT (Vof β) Γ u) :
    RT (Vof β) Γ (fun i => cNeg (u i)) :=
  op_rdf hβ (num_rdf hβ 2) hu

theorem cAnd_rdf (hβ : IsLimit β) (hu : RT (Vof β) Γ u) (hv : RT (Vof β) Γ v) :
    RT (Vof β) Γ (fun i => cAnd (u i) (v i)) :=
  op_rdf hβ (num_rdf hβ 3) (op_rdf hβ hu hv)

theorem cAll_rdf (hβ : IsLimit β) (hu : RT (Vof β) Γ u) (hv : RT (Vof β) Γ v) :
    RT (Vof β) Γ (fun i => cAll (u i) (v i)) :=
  op_rdf hβ (num_rdf hβ 4) (op_rdf hβ hu hv)

/-- `comp j s` is the set of pairs `(n, j (s n))`, `n ∈ ω`. -/
theorem comp_rdf (hβ : IsLimit β) (hω : omega V ∈ β) (hu : RT (Vof β) Γ u)
    (hv : RT (Vof β) Γ v) : RT (Vof β) Γ (fun i => comp (u i) (v i)) := by
  have d : RP (Vof β) Γ.more (fun i => ∀ z, z ∈ Vof β →
      (z ∈ i.2 ↔ ∃ n, n ∈ omega V ∧ z = op n (app (u i.1) (app (v i.1) n)))) := by
    vdef
  refine RT.unique (p := fun i y => ∀ z, z ∈ Vof β →
      (z ∈ y ↔ ∃ n, n ∈ omega V ∧ z = op n (app (u i) (app (v i) n)))) d ?_
  intro i hi
  have hc : comp (u i) (v i) ∈ Vof β := comp_mem_Vof hβ hω (hu.mem_of_inside hi)
  refine ⟨hc, fun y hy => ?_⟩
  exact rel_ext (Vof_trans β) hy hc (fun z => mem_graph (defCompFn (u i) (v i)))

/-- `upd s k x` is the set of pairs `(n, x)` for `n = k` and `(n, s n)` for `n ≠ k`, `n ∈ ω`. -/
theorem upd_rdf (hβ : IsLimit β) (hω : omega V ∈ β) (hu : RT (Vof β) Γ u)
    (hv : RT (Vof β) Γ v) (hw : RT (Vof β) Γ w) :
    RT (Vof β) Γ (fun i => upd (u i) (v i) (w i)) := by
  have d : RP (Vof β) Γ.more (fun i => ∀ z, z ∈ Vof β →
      (z ∈ i.2 ↔ ∃ n, n ∈ omega V ∧
        ((n = v i.1 ∧ z = op n (w i.1)) ∨ (n ≠ v i.1 ∧ z = op n (app (u i.1) n))))) := by
    vdef
  refine RT.unique (p := fun i y => ∀ z, z ∈ Vof β →
      (z ∈ y ↔ ∃ n, n ∈ omega V ∧
        ((n = v i ∧ z = op n (w i)) ∨ (n ≠ v i ∧ z = op n (app (u i) n))))) d ?_
  intro i hi
  have hc : upd (u i) (v i) (w i) ∈ Vof β :=
    upd_mem_Vof hβ hω (hu.mem_of_inside hi) (hw.mem_of_inside hi)
  refine ⟨hc, fun y hy => ?_⟩
  refine rel_ext (Vof_trans β) hy hc (fun z => ?_)
  unfold upd
  rw [mem_graph (defUpdFn (u i) (v i) (w i))]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  by_cases h : n = v i
  · rw [ifSet_pos h]
    exact ⟨fun e => .inl ⟨h, e⟩, fun e => e.elim (fun e => e.2) (fun e => (e.1 h).elim)⟩
  · rw [ifSet_neg h]
    exact ⟨fun e => .inr ⟨h, e⟩, fun e => e.elim (fun e => (h e.1).elim) (fun e => e.2)⟩

end

/-- The set of formula codes is the least set closed under the formation rules; it is an
element of every limit level above `ω`, and leastness may be tested inside the level. -/
theorem Form_rdf (hβ : IsLimit β) (hω : omega V ∈ β) : RT (Vof β) Γ (fun _ => Form V) := by
  have d : RP (Vof β) Γ.more (fun i => FormClosed i.2 ∧
      ∀ G, G ∈ Vof β → FormClosed G → i.2 ⊆ G) := by
    vdef
  refine RT.unique (p := fun _ y => FormClosed y ∧ ∀ G, G ∈ Vof β → FormClosed G → y ⊆ G) d ?_
  intro i _
  refine ⟨Form_mem_Vof hβ hω, fun y _ => ?_⟩
  constructor
  · rintro ⟨hc, hl⟩
    exact Form_eq_iff.mpr ⟨hc, fun G hG z hz =>
      Form_subset_of_closed hG z (hl _ (Form_mem_Vof hβ hω) formClosed_Form z hz)⟩
  · rintro rfl
    exact ⟨formClosed_Form, fun G _ hG => Form_subset_of_closed hG⟩

/-! ## Definability of the class inside a limit level -/

namespace MInternal

theorem SatClause_rd (hβ : IsLimit β) (hω : omega V ∈ β) :
    RD₂ (Vof β) (SatClause (V := V)) := by
  vdef

/-- The satisfaction graph of an element of a limit level above `ω` is an element of it. -/
theorem satGraph_mem_Vof (hβ : IsLimit β) (hω : omega V ∈ β) {W : V} (hW : W ∈ Vof β) :
    graph (Form V) (Sat W) ∈ Vof β :=
  Vof_lim_fun hβ (isFun_graph_Sat W) (Form_mem_Vof hβ hω)
    (Vof_lim_pow hβ (Vof_lim_funcs hβ (Vof_lim_omega hβ hω) hW))

/-- Satisfaction in an element `W` of the level, through a witness inside the level. -/
theorem mem_Sat_iff (hβ : IsLimit β) (hω : omega V ∈ β) {s W φ : V} (hW : W ∈ Vof β)
    (hφ : φ ∈ Form V) :
    s ∈ Sat W φ ↔ ∃ g, g ∈ Vof β ∧ SatClause W g ∧ s ∈ app g φ := by
  constructor
  · intro h
    refine ⟨graph (Form V) (Sat W), satGraph_mem_Vof hβ hω hW, Sat_graph_clause W, ?_⟩
    rw [app_graph_Sat hφ]
    exact h
  · rintro ⟨g, _, hg, h⟩
    rw [← hg.app_eq φ hφ]
    exact h

theorem omega_mem_of_limit_mem (hβ : IsLimit β) {γ : V} (hγ : IsLimit γ) (h : γ ∈ β) :
    omega V ∈ β :=
  hβ.ord.subset_mem ord_omega h hγ.omega_subset

theorem CInt_loc (hβ : IsLimit β) : RD₂ (Vof β) (CInt (V := V)) := by
  rcases Classical.em (omega V ∈ β) with hω | hω
  · have hS : RD₂ (Vof β) (SatClause (V := V)) := SatClause_rd hβ hω
    have d : RD₂ (Vof β) (fun γ t : V => IsLimit γ ∧ IsFun t (Vof γ) (Vof γ) ∧
        ∃ g, g ∈ Vof β ∧ SatClause (Vof γ) g ∧
          ∀ φ, φ ∈ Form V → ∀ s, s ∈ funcs (omega V) (Vof γ) →
            (s ∈ app g φ ↔ comp t s ∈ app g φ)) := by
      vdef
    apply d.congr
    intro γ t hγ _
    unfold CInt
    refine and_congr_right fun _ => ?_
    rw [IElem_iff_exists]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨g, _, hg, h⟩
      exact ⟨g, hg, h⟩
    · rintro ⟨g, hg, h⟩
      refine ⟨g, ?_, hg, h⟩
      rw [hg.eq]
      exact satGraph_mem_Vof hβ hω (Vof_lim_Vof hβ hγ)
  · intro Γ x y hx hy
    refine (RP.const False).congr fun i hi => ⟨False.elim, fun h => hω ?_⟩
    have hl : IsLimit (x i) := h.1
    exact omega_mem_of_limit_mem hβ hl ((Vof_lim_ord hβ hl.ord).mp (hx.mem_of_inside hi))

end MInternal

theorem CInt_good : GoodClass (CInt (V := V)) where
  lim := fun h => h.1
  elem := fun h => h.2.elementary
  df := by
    unfold CInt
    definable
  loc := fun _ hβ => MInternal.CInt_loc hβ

/-! ## Restriction to a fixed lower level -/

theorem CInt_restr : RestrClosed (CInt (V := V)) := by
  rintro β j γ ⟨hβ, hj⟩ hγ hγβ hfix
  have e : Elementary (Vof β) j := hj.elementary
  have hω : omega V ∈ β := omega_mem_of_limit_mem hβ hγ hγβ
  have hωV : omega V ∈ Vof β := Vof_lim_omega hβ hω
  have hγV : γ ∈ Vof β := (Vof_lim_ord hβ hγ.ord).mpr hγβ
  have hW : Vof γ ∈ Vof β := Vof_lim_Vof hβ hγV
  have hjW : app j (Vof γ) = Vof γ := by rw [e.map_Vof hβ hγV, hfix]
  have hr : IsFun (restr j (Vof γ)) (Vof γ) (Vof γ) :=
    isFun_restr fun x hx => e.maps_Vof hβ hγβ hfix hx
  have hFV : Form V ⊆ Vof β := Form_subset_Vof hβ hω
  -- `j` fixes the formula codes
  have hfixφ : ∀ φ, φ ∈ Form V → app j φ = φ := by
    refine Form.fixed (Vof_trans β) hFV (fun n hn => e.map_nat hβ hn) ?_
    intro x y hxy hx hy
    have t := Vof_trans β
    have h1 : up x x ∈ Vof β := t _ hxy _ (mem_up.mpr (.inl rfl))
    have h2 : up x y ∈ Vof β := t _ hxy _ (mem_up.mpr (.inr rfl))
    have hxV : x ∈ Vof β := t _ h1 _ (mem_up.mpr (.inl rfl))
    have hyV : y ∈ Vof β := t _ h2 _ (mem_up.mpr (.inr rfl))
    rw [e.map_op hβ hxV hyV, hx, hy]
  -- satisfaction in an element of the level is definable in the level
  have hS : RD₂ (Vof β) (SatClause (V := V)) := SatClause_rd hβ hω
  have d : RD₃ (Vof β) (fun s w φ : V => ∃ g, g ∈ Vof β ∧ SatClause w g ∧ s ∈ app g φ) := by
    vdef
  refine ⟨hγ, hr, fun φ hφ s hs => ?_⟩
  have hsf : IsFun s (omega V) (Vof γ) := mem_funcs.mp hs
  have hsV : s ∈ Vof β := Vof_lim_fun hβ hsf hωV hW
  have hφV : φ ∈ Vof β := hFV φ hφ
  -- `j s = (j ↾ Vof γ) ∘ s`
  have hjs : app j s = comp (restr j (Vof γ)) s := by
    have h1 : IsFun (app j s) (omega V) (Vof γ) := by
      have := (e.isFun_iff hβ hsV hωV hW).mp hsf
      rw [e.map_omega hβ hω, hjW] at this
      exact this
    refine h1.ext (isFun_comp hr hsf) fun n hn => ?_
    rw [app_comp hn, app_restr (hsf.app hn)]
    have h2 := e.map_app hβ hsV (Vof_lim_nat hβ hn)
    rw [e.map_nat hβ hn] at h2
    exact h2.symm
  have tr := e.transfer₃ (p := fun s w φ : V => ∃ g, g ∈ Vof β ∧ SatClause w g ∧ s ∈ app g φ)
    @d hsV hW hφV
  rw [hjW, hfixφ φ hφ, hjs] at tr
  exact (mem_Sat_iff hβ hω hW hφ).trans (tr.trans (mem_Sat_iff hβ hω hW hφ).symm)

end
end Bk
