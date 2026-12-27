import MRelLib

/-!
# Basic facts about elementary self-maps of limit levels

`e : Elementary (Vof β) j` with `hβ : IsLimit β`.  Proofs go through `Elementary.transferₙ` /
`Elementary.termₙ` (MRel) and the rules of `MRelLib` (tactic `vdef`).
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V] {β j x y z f A B c n ξ a t γ : V}

/-! ## Membership, equality, basic operations -/

theorem Elementary.app_mem (e : Elementary (Vof β) j) (hx : x ∈ Vof β) : app j x ∈ Vof β :=
  e.1.app hx
theorem Elementary.mem_iff (e : Elementary (Vof β) j) (hx : x ∈ Vof β) (hy : y ∈ Vof β) :
    x ∈ y ↔ app j x ∈ app j y := (e.fragment (Vof_trans β)).preserves hx hy
theorem Elementary.eq_iff (e : Elementary (Vof β) j) (hx : x ∈ Vof β) (hy : y ∈ Vof β) :
    x = y ↔ app j x = app j y := (e.fragment (Vof_trans β)).injective hx hy
theorem Elementary.subset_iff (e : Elementary (Vof β) j) (hx : x ∈ Vof β) (hy : y ∈ Vof β) :
    x ⊆ y ↔ app j x ⊆ app j y := by
  have hM : TransSet (Vof β) := Vof_trans β
  exact e.transfer₂ (p := fun x y => x ⊆ y) (by rdefinable) hx hy
theorem Elementary.map_empty (hβ : IsLimit β) (e : Elementary (Vof β) j) : app j ∅ = ∅ :=
  (e.transfer₁ (p := fun x => x = ∅) (by vdef) (Vof_lim_empty hβ)).mp rfl
theorem Elementary.map_succ (hβ : IsLimit β) (e : Elementary (Vof β) j) (hx : x ∈ Vof β) :
    app j (succ x) = succ (app j x) :=
  e.term₁ (f := succ) (by vdef) hx
theorem Elementary.map_up (hβ : IsLimit β) (e : Elementary (Vof β) j) (hx : x ∈ Vof β)
    (hy : y ∈ Vof β) : app j (up x y) = up (app j x) (app j y) :=
  e.term₂ (f := up) (by vdef) hx hy
theorem Elementary.map_op (hβ : IsLimit β) (e : Elementary (Vof β) j) (hx : x ∈ Vof β)
    (hy : y ∈ Vof β) : app j (op x y) = op (app j x) (app j y) :=
  e.term₂ (f := op) (by vdef) hx hy
theorem Elementary.map_app (hβ : IsLimit β) (e : Elementary (Vof β) j) (hf : f ∈ Vof β)
    (hx : x ∈ Vof β) : app j (app f x) = app (app j f) (app j x) :=
  e.term₂ (f := app) (by vdef) hf hx
theorem Elementary.map_cap (hβ : IsLimit β) (e : Elementary (Vof β) j) (hx : x ∈ Vof β)
    (hy : y ∈ Vof β) : app j (cap x y) = cap (app j x) (app j y) :=
  e.term₂ (f := cap) (by vdef) hx hy
theorem Elementary.isFun_iff (hβ : IsLimit β) (e : Elementary (Vof β) j) (hf : f ∈ Vof β)
    (hA : A ∈ Vof β) (hB : B ∈ Vof β) :
    IsFun f A B ↔ IsFun (app j f) (app j A) (app j B) :=
  e.transfer₃ (p := IsFun) (by vdef) hf hA hB

/-! ## Ordinals -/

theorem Elementary.ord_iff (hβ : IsLimit β) (e : Elementary (Vof β) j) (hx : x ∈ Vof β) :
    Ord x ↔ Ord (app j x) :=
  e.transfer₁ (p := Ord) (by vdef) hx
theorem Elementary.isLimit_iff (hβ : IsLimit β) (e : Elementary (Vof β) j) (hx : x ∈ Vof β) :
    IsLimit x ↔ IsLimit (app j x) :=
  e.transfer₁ (p := IsLimit) (by vdef) hx
/-- Ordinals are not moved down. -/
theorem Elementary.ord_le (hβ : IsLimit β) (e : Elementary (Vof β) j) (hx : x ∈ β) :
    x ⊆ app j x := by
  have hox : Ord x := hβ.ord.mem hx
  have hxV : x ∈ Vof β := ord_subset_Vof hβ.ord x hx
  have hoj : Ord (app j x) := (e.ord_iff hβ hxV).mp hox
  rcases Ord.mem_or_subset hoj hox with hlt | hle
  · exfalso
    have dp : D₁ (fun u : V => app j u ∈ u) := by definable
    have hs : sep β (fun u : V => app j u ∈ u) ⊆ β := fun z hz => ((mem_sep dp).mp hz).1
    have hn : sep β (fun u : V => app j u ∈ u) ≠ ∅ := neEmpty_of_mem ((mem_sep dp).mpr ⟨hx, hlt⟩)
    obtain ⟨m, hm, hmin⟩ := Ord.minimal hβ.ord hs hn
    obtain ⟨hmβ, hjm⟩ := (mem_sep dp).mp hm
    have hjmβ : app j m ∈ β := hβ.ord.mem_trans hmβ hjm
    have hmV : m ∈ Vof β := ord_subset_Vof hβ.ord m hmβ
    have hjmV : app j m ∈ Vof β := ord_subset_Vof hβ.ord _ hjmβ
    have h2 : app j (app j m) ∈ app j m := (e.mem_iff hjmV hmV).mp hjm
    have h3 : app j m ∈ sep β (fun u : V => app j u ∈ u) := (mem_sep dp).mpr ⟨hjmβ, h2⟩
    exact mem_not_self _ (hmin _ h3 _ hjm)
  · exact hle
theorem Elementary.ord_mem (hβ : IsLimit β) (e : Elementary (Vof β) j) (hx : x ∈ β) :
    app j x ∈ β := by
  have hox : Ord x := hβ.ord.mem hx
  have hxV : x ∈ Vof β := ord_subset_Vof hβ.ord x hx
  exact (Vof_lim_ord hβ ((e.ord_iff hβ hxV).mp hox)).mp (e.1.app hxV)
/-- A fixed ordinal bounds the images of the ordinals below it. -/
theorem Elementary.lt_of_fixed (hβ : IsLimit β) (e : Elementary (Vof β) j) (hy : y ∈ β)
    (hfix : app j y = y) (hx : x ∈ y) : app j x ∈ y := by
  have hyV : y ∈ Vof β := ord_subset_Vof hβ.ord y hy
  have hxV : x ∈ Vof β := Vof_trans β y hyV x hx
  have h := (e.mem_iff hxV hyV).mp hx
  rw [hfix] at h
  exact h
theorem Elementary.map_nat (hβ : IsLimit β) (e : Elementary (Vof β) j) (hn : n ∈ omega V) :
    app j n = n := by
  have dp : D₁ (fun n : V => app j n = n) := by definable
  refine omega_induction (fun n : V => app j n = n) dp (e.map_empty hβ) ?_ n hn
  intro k hk ih
  show app j (succ k) = succ k
  rw [e.map_succ hβ (Vof_lim_nat hβ hk), ih]
theorem Elementary.map_omega (hβ : IsLimit β) (e : Elementary (Vof β) j) (hω : omega V ∈ β) :
    app j (omega V) = omega V :=
  ((e.transfer₁ (p := fun x => x = omega V) (by vdef) (Vof_lim_omega hβ hω)).mp rfl)
/-- `nextLim x` is definable from `x` when it is an element of the level. -/
theorem Elementary.map_nextLim (hβ : IsLimit β) (e : Elementary (Vof β) j) (hx : x ∈ β)
    (h : nextLim x ∈ β) : app j (nextLim x) = nextLim (app j x) := by
  have hox : Ord x := hβ.ord.mem hx
  have hxV : x ∈ Vof β := ord_subset_Vof hβ.ord x hx
  have hnV : nextLim x ∈ Vof β := ord_subset_Vof hβ.ord _ h
  have hoj : Ord (app j x) := (e.ord_iff hβ hxV).mp hox
  obtain ⟨h1, h2, h3⟩ := nextLim_spec hox
  have hp : IsLimit (nextLim x) ∧ x ∈ nextLim x ∧
      ∀ ρ, ρ ∈ nextLim x → ¬ (IsLimit ρ ∧ x ∈ ρ) :=
    ⟨h1, h2, fun ρ hρ hh => mem_not_self ρ (h3 ρ hh.1 hh.2 ρ hρ)⟩
  have hq := (e.transfer₂ (p := fun ν x : V => IsLimit ν ∧ x ∈ ν ∧
      ∀ ρ, ρ ∈ ν → ¬ (IsLimit ρ ∧ x ∈ ρ)) (by vdef) hnV hxV).mp hp
  obtain ⟨k1, k2, k3⟩ := hq
  obtain ⟨g1, g2, g3⟩ := nextLim_spec hoj
  have hsub : nextLim (app j x) ⊆ app j (nextLim x) := g3 _ k1 k2
  apply Classical.byContradiction
  intro hne
  have hmem : nextLim (app j x) ∈ app j (nextLim x) :=
    Ord.mem_of_subset_ne g1.ord k1.ord hsub (fun h => hne h.symm)
  exact k3 _ hmem ⟨g1, g2⟩
/-- The critical point is strictly below its image. -/
theorem Elementary.crit_lt (hβ : IsLimit β) (e : Elementary (Vof β) j) (hc : CriticalAt j c)
    (hcβ : c ∈ β) : c ∈ app j c := by
  have hcV : c ∈ Vof β := ord_subset_Vof hβ.ord c hcβ
  exact Ord.mem_of_subset_ne hc.1 ((e.ord_iff hβ hcV).mp hc.1) (e.ord_le hβ hcβ)
    (fun h => hc.2.1 h.symm)
/-- The critical point is a limit ordinal. -/
theorem Elementary.crit_limit (hβ : IsLimit β) (e : Elementary (Vof β) j) (hc : CriticalAt j c)
    (hcβ : c ∈ β) : IsLimit c := by
  have hcV : c ∈ Vof β := ord_subset_Vof hβ.ord c hcβ
  rcases Ord.cases hc.1 with h0 | ⟨z, hz, hs⟩ | hl
  · exfalso
    apply hc.2.1
    rw [h0]
    exact e.map_empty hβ
  · exfalso
    apply hc.2.1
    have hzc : z ∈ c := by rw [hs]; exact self_mem_succ z
    have hzV : z ∈ Vof β := Vof_trans β c hcV z hzc
    rw [hs, e.map_succ hβ hzV, hc.2.2 z hzc]
  · exact hl
theorem Elementary.crit_iff (hβ : IsLimit β) (e : Elementary (Vof β) j) (ht : t ∈ Vof β)
    (hc : c ∈ Vof β) : CriticalAt t c ↔ CriticalAt (app j t) (app j c) :=
  e.transfer₂ (p := CriticalAt) (by vdef) ht hc

/-! ## Levels and the room function -/

theorem Elementary.map_Vof (hβ : IsLimit β) (e : Elementary (Vof β) j) (hξ : ξ ∈ Vof β) :
    app j (Vof ξ) = Vof (app j ξ) :=
  e.term₁ (f := Vof) (by vdef) hξ
/-- A level whose index is fixed is mapped into itself. -/
theorem Elementary.maps_Vof (hβ : IsLimit β) (e : Elementary (Vof β) j) (hξ : ξ ∈ β)
    (hfix : app j ξ = ξ) (hx : x ∈ Vof ξ) : app j x ∈ Vof ξ := by
  have hξV : ξ ∈ Vof β := ord_subset_Vof hβ.ord ξ hξ
  have hVV : Vof ξ ∈ Vof β := Vof_lim_Vof hβ hξV
  have hxV : x ∈ Vof β := Vof_trans β _ hVV x hx
  have h := (e.mem_iff hxV hVV).mp hx
  rw [e.map_Vof hβ hξV, hfix] at h
  exact h
theorem Elementary.isG_iff (hβ : IsLimit β) (e : Elementary (Vof β) j) (hγ : γ ∈ Vof β)
    (hx : x ∈ Vof β) : IsG γ x ↔ IsG (app j γ) (app j x) :=
  e.transfer₂ (p := IsG) (by vdef) hγ hx
/-- If `G x` is an element of the level, so is `G (j x)`, and `j (G x) = G (j x)`. -/
theorem Elementary.map_G (hβ : IsLimit β) (e : Elementary (Vof β) j) (hx : x ∈ β)
    (hG : G x ∈ β) : G (app j x) ∈ β ∧ app j (G x) = G (app j x) := by
  have hox : Ord x := hβ.ord.mem hx
  have hxV : x ∈ Vof β := ord_subset_Vof hβ.ord x hx
  have hGV : G x ∈ Vof β := ord_subset_Vof hβ.ord _ hG
  have h := (e.isG_iff hβ hGV hxV).mp ⟨hox, rfl⟩
  have h2 : app j (G x) = G (app j x) := h.2
  refine ⟨?_, h2⟩
  rw [← h2]
  exact e.ord_mem hβ hG

/-! ## Restrictions -/

theorem app_restr {W : V} (hx : x ∈ W) : app (restr j W) x = app j x := by
  have d : T₁ (fun u : V => app j u) := by definable
  exact app_graph d hx
theorem isFun_restr {W B : V} (h : ∀ x, x ∈ W → app j x ∈ B) : IsFun (restr j W) W B := by
  have d : T₁ (fun u : V => app j u) := by definable
  exact isFun_graph d h

/-! ## Facts about the class `DCls` -/

variable {C : V → V → Prop}

theorem DCls.elem (hC : GoodClass C) (h : DCls C a y t) : Elementary (Vof (G y)) t := hC.elem h.2.2.1
theorem DCls.orda (h : DCls C a y t) : Ord a := h.1.mem h.2.1
/-- `ν = nextLim a` lies below the height. -/
theorem DCls.nu_mem (h : DCls C a y t) : nextLim a ∈ G y := by
  have hoa : Ord a := h.1.mem h.2.1
  have hGa : G a ∈ G y := G_mem_G h.1 h.2.1
  have hsub : nextLim a ⊆ G a := (nextLim_spec hoa).2.2 _ (G_isLimit hoa) (self_mem_G hoa)
  exact Ord.subset_mem (G_ord h.1) (isLimit_nextLim hoa).ord hGa hsub
theorem DCls.fix_nu (hC : GoodClass C) (h : DCls C a y t) : app t (nextLim a) = nextLim a := by
  have hoa : Ord a := h.1.mem h.2.1
  have hl : IsLimit (G y) := G_isLimit h.1
  have e : Elementary (Vof (G y)) t := hC.elem h.2.2.1
  have haG : a ∈ G y := hl.ord.mem_trans (self_mem_G h.1) h.2.1
  have hν : nextLim a ∈ G y := DCls.nu_mem h
  rw [e.map_nextLim hl haG hν, h.2.2.2.1]
theorem DCls.maps_Vof_nu (hC : GoodClass C) (h : DCls C a y t) (hz : z ∈ Vof (nextLim a)) :
    app t z ∈ Vof (nextLim a) := by
  have hl : IsLimit (G y) := G_isLimit h.1
  have e : Elementary (Vof (G y)) t := hC.elem h.2.2.1
  exact e.maps_Vof hl (DCls.nu_mem h) (DCls.fix_nu hC h) hz
/-- Ordinals below `y` stay below `y`. -/
theorem DCls.lt (hC : GoodClass C) (h : DCls C a y t) (hx : x ∈ y) : app t x ∈ y := by
  have hl : IsLimit (G y) := G_isLimit h.1
  have e : Elementary (Vof (G y)) t := hC.elem h.2.2.1
  exact e.lt_of_fixed hl (self_mem_G h.1) h.2.2.2.2.1 hx
/-- Ordinals up to `ν` are sent to ordinals up to `ν`. -/
theorem DCls.le_nu (hC : GoodClass C) (h : DCls C a y t) (hx : Ord x) (hxν : x ⊆ nextLim a) :
    app t x ⊆ nextLim a := by
  have hoa : Ord a := h.1.mem h.2.1
  have hl : IsLimit (G y) := G_isLimit h.1
  have e : Elementary (Vof (G y)) t := hC.elem h.2.2.1
  have hoν : Ord (nextLim a) := (isLimit_nextLim hoa).ord
  rcases (Ord.subset_iff hx hoν).mp hxν with hlt | heq
  · exact hoν.mem_subset (e.lt_of_fixed hl (DCls.nu_mem h) (DCls.fix_nu hC h) hlt)
  · rw [heq, DCls.fix_nu hC h]
    exact subset_refl' _
/-- A class map is an element of every limit level above its height. -/
theorem GoodClass.mem_Vof (hC : GoodClass C) (hβ : IsLimit β) (h : C γ t) (hγ : γ ∈ β) :
    t ∈ Vof β :=
  Vof_lim_selfmap hβ hγ (hC.elem h).1
theorem DCls.mem_Vof (hC : GoodClass C) (hβ : IsLimit β) (h : DCls C a y t) (hy : G y ∈ β) :
    t ∈ Vof β :=
  hC.mem_Vof hβ h.2.2.1 hy
/-- The class is preserved by elementary maps of a level which contains the height. -/
theorem GoodClass.transfer (hC : GoodClass C) (hβ : IsLimit β) (e : Elementary (Vof β) j)
    (hγ : γ ∈ β) (ht : t ∈ Vof β) : C γ t ↔ C (app j γ) (app j t) := by
  have hl : RD₂ (Vof β) C := hC.loc β hβ
  exact hl.transfer e (ord_subset_Vof hβ.ord γ hγ) ht
/-- `DCls` is definable in the ambient model.  (The hypothesis is `D₂ C`, not `GoodClass C`, so that the
tactic `definable` can discharge it from a local hypothesis `hdf : D₂ C`.) -/
theorem DCls_df (hdf : D₂ C) {Γ : Ctx V} {u v w : Γ.I → V} (du : DT Γ u) (dv : DT Γ v)
    (dw : DT Γ w) : DP Γ (fun i => DCls C (u i) (v i) (w i)) := by
  unfold DCls CriticalAt
  definable

end
end Bk
