import MOrd

/-!
# The cumulative hierarchy `Vof α`
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]
variable {x y z α β γ ξ : V}

/-- One step of the recursion: `V_α = ⋃_{β<α} P(V_β)`. -/
def VStep (α g : V) : V := un (repl α (fun β => pow (app g β)))

theorem VStep_df {Γ : Ctx V} {u v : Γ.I → V} (du : DT Γ u) (dv : DT Γ v) :
    DT Γ (fun i => VStep (u i) (v i)) := by
  unfold VStep
  definable

theorem defVStep : T₂ (VStep (V := V)) := by
  intro Γ u v du dv
  exact VStep_df du dv

/-- The cumulative hierarchy; `∅` off the ordinals. -/
def Vof (α : V) : V := ifSet (Ord α) (ordRec VStep α) ∅

theorem Vof_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) : DT Γ (fun i => Vof (u i)) := by
  unfold Vof
  definable

theorem defVof : T₁ (Vof (V := V)) := by
  intro Γ u du
  exact Vof_df du

theorem Vof_not_ord (h : ¬ Ord α) : Vof α = ∅ := ifSet_neg h

theorem Vof_eq_rec (h : Ord α) : Vof α = ordRec VStep α := ifSet_pos h

theorem mem_Vof (hα : Ord α) : x ∈ Vof α ↔ ∃ β, β ∈ α ∧ x ⊆ Vof β := by
  have df : T₁ (fun β => pow (app (graph α (ordRec VStep)) β)) := by definable
  have e : Vof α = un (repl α (fun β => pow (app (graph α (ordRec VStep)) β))) := by
    rw [Vof_eq_rec hα, ordRec_eq defVStep hα]
    rfl
  rw [e, mem_un]
  constructor
  · rintro ⟨w, hw, hxw⟩
    obtain ⟨β, hβ, rfl⟩ := (mem_repl df).mp hw
    refine ⟨β, hβ, ?_⟩
    have h2 : x ∈ pow (app (graph α (ordRec VStep)) β) := hxw
    rw [app_graph_ordRec defVStep hβ, ← Vof_eq_rec (hα.mem hβ)] at h2
    exact mem_pow.mp h2
  · rintro ⟨β, hβ, h⟩
    refine ⟨_, (mem_repl df).mpr ⟨β, hβ, rfl⟩, ?_⟩
    show x ∈ pow (app (graph α (ordRec VStep)) β)
    rw [app_graph_ordRec defVStep hβ, ← Vof_eq_rec (hα.mem hβ)]
    exact mem_pow.mpr h

theorem ord_of_mem_Vof (hx : x ∈ Vof α) : Ord α := by
  apply Classical.byContradiction
  intro h
  rw [Vof_not_ord h] at hx
  exact not_mem_empty x hx

theorem Vof_trans (α : V) : TransSet (Vof α) := by
  classical
  by_cases hα : Ord α
  · refine ord_induction (fun a => TransSet (Vof a)) (by definable) ?_ α hα
    intro a ha ih x hx z hz
    obtain ⟨β, hβ, hxβ⟩ := (mem_Vof ha).mp hx
    exact (mem_Vof ha).mpr ⟨β, hβ, ih β hβ z (hxβ z hz)⟩
  · rw [Vof_not_ord hα]
    intro y hy
    exact (not_mem_empty y hy).elim

theorem Vof_mono (hα : Ord α) (hβ : Ord β) (h : β ⊆ α) : Vof β ⊆ Vof α := by
  intro x hx
  obtain ⟨γ, hγ, hxγ⟩ := (mem_Vof hβ).mp hx
  exact (mem_Vof hα).mpr ⟨γ, h γ hγ, hxγ⟩

theorem Vof_mem_Vof (hα : Ord α) (h : β ∈ α) : Vof β ∈ Vof α :=
  (mem_Vof hα).mpr ⟨β, h, subset_refl' _⟩

theorem Vof_succ (hα : Ord α) : Vof (succ α) = pow (Vof α) := by
  apply ext
  intro x
  rw [mem_Vof hα.succ, mem_pow]
  constructor
  · rintro ⟨β, hβ, hx⟩
    have oβ := hα.succ.mem hβ
    exact fun z hz => Vof_mono hα oβ ((oβ.mem_succ_iff hα).mp hβ) z (hx z hz)
  · intro h
    exact ⟨α, self_mem_succ α, h⟩

theorem mem_Vof_succ (hα : Ord α) : x ∈ Vof (succ α) ↔ x ⊆ Vof α := by
  rw [Vof_succ hα, mem_pow]

theorem Vof_empty : Vof (∅ : V) = ∅ := by
  apply ext
  intro x
  rw [mem_Vof ord_empty]
  constructor
  · rintro ⟨β, hβ, _⟩
    exact (not_mem_empty β hβ).elim
  · intro h
    exact (not_mem_empty x h).elim

theorem Vof_sub_mem (hx : x ∈ Vof α) (hy : y ⊆ x) : y ∈ Vof α := by
  have hα := ord_of_mem_Vof hx
  obtain ⟨β, hβ, hxβ⟩ := (mem_Vof hα).mp hx
  exact (mem_Vof hα).mpr ⟨β, hβ, fun z hz => hxβ z (hy z hz)⟩

theorem ord_subset_Vof (hα : Ord α) : α ⊆ Vof α := by
  refine ord_induction (fun a => a ⊆ Vof a) (by definable) ?_ α hα
  intro a ha ih γ hγ
  exact (mem_Vof ha).mpr ⟨γ, hγ, ih γ hγ⟩

theorem ord_not_mem_Vof (hα : Ord α) : α ∉ Vof α := by
  refine ord_induction (fun a => a ∉ Vof a) (by definable) ?_ α hα
  intro a ha ih h
  obtain ⟨γ, hγ, hsub⟩ := (mem_Vof ha).mp h
  exact ih γ hγ (hsub γ hγ)

theorem ord_mem_Vof_iff (hα : Ord α) (hβ : Ord β) : β ∈ Vof α ↔ β ∈ α := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact ord_not_mem_Vof hα (Vof_sub_mem h (hα.of_not_mem hβ hn))
  · intro h
    exact (mem_Vof hα).mpr ⟨β, h, ord_subset_Vof hβ⟩

theorem Vof_limit (h : IsLimit α) : x ∈ Vof α ↔ ∃ β, β ∈ α ∧ x ∈ Vof β := by
  rw [mem_Vof h.1]
  constructor
  · rintro ⟨β, hβ, hx⟩
    exact ⟨succ β, h.2.2 β hβ, (mem_Vof_succ (h.1.mem hβ)).mpr hx⟩
  · rintro ⟨β, hβ, hx⟩
    have oβ := h.1.mem hβ
    obtain ⟨γ, hγ, hxγ⟩ := (mem_Vof oβ).mp hx
    exact ⟨γ, h.1.mem_trans hβ hγ, hxγ⟩

/-! ### bounds one level at a time -/

theorem Vof_subset_succ (hα : Ord α) : Vof α ⊆ Vof (succ α) :=
  Vof_mono hα.succ hα (Ord.self_subset_succ α)

theorem up_mem_Vof_succ (hα : Ord α) (hx : x ∈ Vof α) (hy : y ∈ Vof α) :
    up x y ∈ Vof (succ α) := by
  rw [mem_Vof_succ hα]
  intro z hz
  rcases mem_up.mp hz with rfl | rfl
  · exact hx
  · exact hy

theorem op_mem_Vof_succ2 (hα : Ord α) (hx : x ∈ Vof α) (hy : y ∈ Vof α) :
    op x y ∈ Vof (succ (succ α)) :=
  up_mem_Vof_succ hα.succ (up_mem_Vof_succ hα hx hx) (up_mem_Vof_succ hα hx hy)

theorem un_mem_Vof (hx : x ∈ Vof α) : un x ∈ Vof α := by
  have hα := ord_of_mem_Vof hx
  obtain ⟨β, hβ, hxβ⟩ := (mem_Vof hα).mp hx
  refine (mem_Vof hα).mpr ⟨β, hβ, ?_⟩
  intro z hz
  obtain ⟨w, hw, hzw⟩ := mem_un.mp hz
  exact Vof_trans β w (hxβ w hw) z hzw

theorem pow_mem_Vof_succ (hα : Ord α) (hx : x ∈ Vof α) : pow x ∈ Vof (succ α) := by
  rw [mem_Vof_succ hα]
  intro z hz
  exact Vof_sub_mem hx (mem_pow.mp hz)

theorem fun_mem_Vof (hα : Ord α) {f A B : V} (hf : IsFun f A B) (hA : A ⊆ Vof α)
    (hB : B ⊆ Vof α) : f ∈ Vof (succ (succ (succ α))) := by
  rw [mem_Vof_succ hα.succ.succ]
  intro z hz
  obtain ⟨u, hu, rfl⟩ := hf.mem.mp hz
  exact op_mem_Vof_succ2 hα (hA u hu) (hB _ (hf.app hu))

/-! ### closure of limit levels -/

theorem Vof_lim_common (h : IsLimit β) (hx : x ∈ Vof β) (hy : y ∈ Vof β) :
    ∃ γ, γ ∈ β ∧ x ∈ Vof γ ∧ y ∈ Vof γ := by
  obtain ⟨γ, hγ, hxγ⟩ := (Vof_limit h).mp hx
  obtain ⟨δ, hδ, hyδ⟩ := (Vof_limit h).mp hy
  have oγ := h.1.mem hγ
  have oδ := h.1.mem hδ
  rcases oγ.subset_total oδ with hs | hs
  · exact ⟨δ, hδ, Vof_mono oδ oγ hs x hxγ, hyδ⟩
  · exact ⟨γ, hγ, hxγ, Vof_mono oγ oδ hs y hyδ⟩

theorem Vof_lim_up (h : IsLimit β) (hx : x ∈ Vof β) (hy : y ∈ Vof β) : up x y ∈ Vof β := by
  obtain ⟨γ, hγ, hxγ, hyγ⟩ := Vof_lim_common h hx hy
  exact (Vof_limit h).mpr ⟨succ γ, h.2.2 γ hγ, up_mem_Vof_succ (h.1.mem hγ) hxγ hyγ⟩

theorem Vof_lim_op (h : IsLimit β) (hx : x ∈ Vof β) (hy : y ∈ Vof β) : op x y ∈ Vof β :=
  Vof_lim_up h (Vof_lim_up h hx hx) (Vof_lim_up h hx hy)

theorem Vof_lim_pow (h : IsLimit β) (hx : x ∈ Vof β) : pow x ∈ Vof β := by
  obtain ⟨γ, hγ, hxγ⟩ := (Vof_limit h).mp hx
  exact (Vof_limit h).mpr ⟨succ γ, h.2.2 γ hγ, pow_mem_Vof_succ (h.1.mem hγ) hxγ⟩

theorem Vof_lim_succ (h : IsLimit β) (hx : x ∈ Vof β) : succ x ∈ Vof β :=
  un_mem_Vof (Vof_lim_up h hx (Vof_lim_up h hx hx))

theorem empty_mem_Vof (hα : Ord α) (h : α ≠ ∅) : (∅ : V) ∈ Vof α :=
  (mem_Vof hα).mpr ⟨∅, hα.empty_mem h, empty_subset' _⟩

theorem omega_mem_Vof (hα : Ord α) (h : omega V ∈ α) : omega V ∈ Vof α :=
  (ord_mem_Vof_iff hα ord_omega).mpr h

theorem fun_mem_Vof_lim (hβ : Ord β) (hγ : Ord γ) (hr : nextLim γ ⊆ β) {f A B : V}
    (hf : IsFun f A B) (hA : A ⊆ Vof γ) (hB : B ⊆ Vof γ) : f ∈ Vof β := by
  obtain ⟨hl, hm, _⟩ := nextLim_spec hγ
  have h3 : succ (succ (succ γ)) ∈ β := hr _ (hl.2.2 _ (hl.2.2 _ (hl.2.2 _ hm)))
  exact Vof_mono hβ hγ.succ.succ.succ (hβ.mem_subset h3) f (fun_mem_Vof hγ hf hA hB)

theorem desc_empty_or {p : V → Prop} : desc p = ∅ ∨ p (desc p) := by
  classical
  by_cases h : ∃ x : V, ∀ y : V, p y ↔ y = x
  · obtain ⟨x, hx⟩ := h
    have hp : p x := (hx x).mpr rfl
    rw [desc_eq hp (fun y hy => (hx y).mp hy)]
    exact .inr hp
  · left
    rw [desc, dif_neg h]

theorem app_empty_or (g x : V) : app g x = ∅ ∨ op x (app g x) ∈ g :=
  desc_empty_or (p := fun y => op x y ∈ g)

theorem app_mem_Vof (hα : Ord α) (h : α ≠ ∅) {g x : V} (hg : g ∈ Vof α) : app g x ∈ Vof α := by
  rcases app_empty_or g x with e | e
  · rw [e]
    exact empty_mem_Vof hα h
  · have t := Vof_trans α
    have h1 : op x (app g x) ∈ Vof α := t g hg _ e
    have h2 : up x (app g x) ∈ Vof α := t _ h1 _ (mem_up.mpr (.inr rfl))
    exact t _ h2 _ (mem_up.mpr (.inr rfl))

/-! ### the graph of `Vof` on an ordinal -/

theorem isFun_graph_Vof (hξ : Ord ξ) : IsFun (graph (succ ξ) Vof) (succ ξ) (pow (Vof ξ)) := by
  apply isFun_graph defVof
  intro i hi
  have oi := hξ.succ.mem hi
  exact mem_pow.mpr (Vof_mono hξ oi ((oi.mem_succ_iff hξ).mp hi))

theorem Vof_graph_char (hξ : Ord ξ) {f : V} :
    f = graph (succ ξ) Vof ↔
      (IsFun f (succ ξ) (pow (Vof ξ)) ∧
        ∀ i, i ∈ succ ξ → ∀ z, (z ∈ app f i ↔ ∃ k, k ∈ i ∧ z ⊆ app f k)) := by
  have hfun := isFun_graph_Vof hξ
  constructor
  · rintro rfl
    refine ⟨hfun, ?_⟩
    intro i hi z
    have oi := hξ.succ.mem hi
    rw [app_graph defVof hi, mem_Vof oi]
    constructor
    · rintro ⟨k, hk, hz⟩
      exact ⟨k, hk, by rw [app_graph defVof (hξ.succ.mem_trans hi hk)]; exact hz⟩
    · rintro ⟨k, hk, hz⟩
      exact ⟨k, hk, by rw [app_graph defVof (hξ.succ.mem_trans hi hk)] at hz; exact hz⟩
  · rintro ⟨hf, hrec⟩
    have key : ∀ i, i ∈ succ ξ → app f i = Vof i := by
      refine hξ.succ.induction (fun i => app f i = Vof i) (by definable) ?_
      intro i hi ih
      apply ext
      intro z
      rw [hrec i hi z, mem_Vof (hξ.succ.mem hi)]
      constructor
      · rintro ⟨k, hk, hz⟩
        exact ⟨k, hk, by rw [← ih k hk]; exact hz⟩
      · rintro ⟨k, hk, hz⟩
        exact ⟨k, hk, by rw [ih k hk]; exact hz⟩
    apply hf.ext hfun
    intro i hi
    rw [app_graph defVof hi]
    exact key i hi

theorem Vof_graph_mem (hβ : IsLimit β) (hξ : ξ ∈ β) : graph (succ ξ) Vof ∈ Vof β := by
  have oξ := hβ.1.mem hξ
  have h1 : succ ξ ⊆ Vof (succ ξ) := ord_subset_Vof oξ.succ
  have h2 : pow (Vof ξ) ⊆ Vof (succ ξ) := by
    rw [Vof_succ oξ]
    exact subset_refl' _
  have h3 := fun_mem_Vof oξ.succ (isFun_graph_Vof oξ) h1 h2
  have h4 : succ (succ (succ (succ ξ))) ∈ β := hβ.2.2 _ (hβ.2.2 _ (hβ.2.2 _ (hβ.2.2 _ hξ)))
  exact (Vof_limit hβ).mpr ⟨_, h4, h3⟩

end
end Bk
