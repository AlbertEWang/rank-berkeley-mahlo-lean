import Omega

/-!
# Ordinal infrastructure: limits, least ordinals, sups, `nextLim`, `ordRec`
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]
variable {x y z a b : V}

/-- A limit ordinal (nonzero, closed under successor). -/
def IsLimit (x : V) : Prop := Ord x ∧ x ≠ ∅ ∧ ∀ y, y ∈ x → succ y ∈ x

theorem IsLimit_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) : DP Γ (fun i => IsLimit (u i)) := by
  unfold IsLimit
  definable

theorem eq_of_subset_subset (h : x ⊆ y) (k : y ⊆ x) : x = y :=
  ext fun z => ⟨h z, k z⟩

theorem subset_refl' (x : V) : x ⊆ x := fun _ h => h

theorem empty_subset' (x : V) : (∅ : V) ⊆ x := fun z hz => (not_mem_empty z hz).elim

/-- Induction along all ordinals for a definable predicate. -/
theorem ord_induction (p : V → Prop) (dp : D₁ p)
    (step : ∀ x, Ord x → (∀ y, y ∈ x → p y) → p x) : ∀ x, Ord x → p x := by
  intro x hx
  exact hx.succ.induction p dp (fun z hz ih => step z (hx.succ.mem hz) ih) x (self_mem_succ x)

/-! ### order facts -/

theorem Ord.mem_succ_iff (hx : Ord x) (hy : Ord y) : x ∈ Bk.succ y ↔ x ⊆ y := by
  rw [Bk.mem_succ, hx.subset_iff hy]

set_option linter.unusedVariables false in
theorem Ord.succ_subset_iff (hx : Ord x) (hy : Ord y) : Bk.succ x ⊆ y ↔ x ∈ y := by
  constructor
  · intro h
    exact h x (self_mem_succ x)
  · intro h z hz
    rcases Bk.mem_succ.mp hz with h' | h'
    · exact hy.mem_trans h h'
    · subst h'; exact h

theorem Ord.mem_or_subset (hx : Ord x) (hy : Ord y) : x ∈ y ∨ y ⊆ x := by
  rcases hx.trichotomy hy with h | h | h
  · exact .inl h
  · subst h; exact .inr (fun _ hz => hz)
  · exact .inr (hx.mem_subset h)

theorem Ord.not_mem_iff (hx : Ord x) (hy : Ord y) : x ∉ y ↔ y ⊆ x :=
  ⟨fun h => hy.of_not_mem hx h, fun h hxy => mem_not_self x (h x hxy)⟩

theorem Ord.subset_total (hx : Ord x) (hy : Ord y) : x ⊆ y ∨ y ⊆ x := by
  rcases hx.mem_or_subset hy with h | h
  · exact .inl (hy.mem_subset h)
  · exact .inr h

theorem Ord.empty_mem (hx : Ord x) (h : x ≠ ∅) : (∅ : V) ∈ x := by
  rcases (ord_empty (V := V)).trichotomy hx with h' | h' | h'
  · exact h'
  · exact (h h'.symm).elim
  · exact (not_mem_empty x h').elim

theorem Ord.self_subset_succ (x : V) : x ⊆ Bk.succ x := fun _ hz => Bk.mem_succ.mpr (.inl hz)

theorem IsLimit.ord (h : IsLimit x) : Ord x := h.1

theorem IsLimit.succ_mem (h : IsLimit x) (hy : y ∈ x) : succ y ∈ x := h.2.2 y hy

theorem IsLimit.empty_mem (h : IsLimit x) : (∅ : V) ∈ x := h.1.empty_mem h.2.1

theorem Ord.cases (hx : Ord x) : x = ∅ ∨ (∃ y, Ord y ∧ x = Bk.succ y) ∨ IsLimit x := by
  classical
  by_cases h0 : x = ∅
  · exact .inl h0
  by_cases hl : ∀ y, y ∈ x → Bk.succ y ∈ x
  · exact .inr (.inr ⟨hx, h0, hl⟩)
  · obtain ⟨y, hy⟩ := Classical.not_forall.mp hl
    have hyx : y ∈ x := Classical.byContradiction fun hn => hy (fun h => (hn h).elim)
    have hsy : Bk.succ y ∉ x := fun h => hy (fun _ => h)
    have oy : Ord y := hx.mem hyx
    refine .inr (.inl ⟨y, oy, eq_of_subset_subset ?_ ?_⟩)
    · exact hx.of_not_mem oy.succ hsy
    · exact (oy.succ_subset_iff hx).mpr hyx

theorem isLimit_omega : IsLimit (omega V) :=
  ⟨ord_omega, neEmpty_of_mem empty_mem_omega, fun _ h => succ_mem_omega h⟩

theorem IsLimit.omega_subset (h : IsLimit x) : omega V ⊆ x :=
  Bk.omega_subset ⟨h.empty_mem, h.2.2⟩

theorem IsLimit.not_succ (h : IsLimit x) : x ≠ succ y := by
  intro e
  have h1 : y ∈ x := e ▸ self_mem_succ y
  have h2 : succ y ∈ x := h.2.2 y h1
  rw [← e] at h2
  exact mem_not_self x h2

theorem IsLimit.un_eq (h : IsLimit x) : un x = x := by
  apply ext
  intro z
  constructor
  · intro hz
    obtain ⟨w, hw, hzw⟩ := mem_un.mp hz
    exact h.1.mem_trans hw hzw
  · intro hz
    exact mem_un.mpr ⟨succ z, h.2.2 z hz, self_mem_succ z⟩

/-! ### least ordinal of a definable class -/

theorem exists_least_ord {p : V → Prop} (dp : D₁ p) (h : ∃ x, Ord x ∧ p x) :
    ∃ x, Ord x ∧ p x ∧ ∀ y, Ord y → p y → x ⊆ y := by
  obtain ⟨x, hx, hpx⟩ := h
  have hne : sep (succ x) p ≠ ∅ := neEmpty_of_mem ((mem_sep dp).mpr ⟨self_mem_succ x, hpx⟩)
  obtain ⟨m, hm, hmin⟩ := hx.succ.minimal (fun _ hz => ((mem_sep dp).mp hz).1) hne
  obtain ⟨hmx, hpm⟩ := (mem_sep dp).mp hm
  have om : Ord m := hx.succ.mem hmx
  refine ⟨m, om, hpm, ?_⟩
  intro y hy hpy
  rcases hy.mem_or_subset hx.succ with h1 | h1
  · exact hmin y ((mem_sep dp).mpr ⟨h1, hpy⟩)
  · exact hy.mem_subset (h1 m hmx)

/-- The least ordinal satisfying `p` (`∅` if there is none). -/
def least (p : V → Prop) : V :=
  desc (fun x => Ord x ∧ p x ∧ ∀ y, Ord y → p y → x ⊆ y)

theorem least_spec {p : V → Prop} (dp : D₁ p) (h : ∃ x, Ord x ∧ p x) :
    Ord (least p) ∧ p (least p) ∧ ∀ y, Ord y → p y → least p ⊆ y := by
  obtain ⟨m, hm, hpm, hmin⟩ := exists_least_ord dp h
  have e : least p = m := by
    unfold least
    apply desc_eq (p := fun x => Ord x ∧ p x ∧ ∀ y, Ord y → p y → x ⊆ y) ⟨hm, hpm, hmin⟩
    rintro y ⟨hy, hpy, hymin⟩
    exact eq_of_subset_subset (hymin m hm hpm) (hmin y hy hpy)
  rw [e]
  exact ⟨hm, hpm, hmin⟩

theorem least_df {Γ : Ctx V} {p : Γ.I → V → Prop} (hp : DP Γ.more (fun i => p i.1 i.2)) :
    DT Γ (fun i => least (p i)) := by
  unfold least
  apply desc_df
  apply DP.and (Ord_df .last)
  apply DP.and hp
  apply DP.all
  apply DP.imp (Ord_df .last)
  apply DP.imp hp.skip
  exact DT.sub DT.last.old .last

theorem least_eq {p : V → Prop} {m : V} (hm : Ord m) (hpm : p m)
    (hmin : ∀ y, Ord y → p y → m ⊆ y) : least p = m := by
  unfold least
  apply desc_eq (p := fun x => Ord x ∧ p x ∧ ∀ y, Ord y → p y → x ⊆ y) ⟨hm, hpm, hmin⟩
  rintro y ⟨hy, hpy, hymin⟩
  exact eq_of_subset_subset (hymin m hm hpm) (hmin y hy hpy)

/-! ### sups of sets of ordinals -/

set_option linter.unusedVariables false in
theorem un_ord_le (ha : ∀ y, y ∈ a → Ord y) (hb : Ord b) (h : ∀ y, y ∈ a → y ⊆ b) : un a ⊆ b := by
  intro z hz
  obtain ⟨w, hw, hzw⟩ := mem_un.mp hz
  exact h w hw z hzw

theorem subset_un_of_mem (hy : y ∈ a) : y ⊆ un a :=
  fun _ hz => mem_un.mpr ⟨y, hy, hz⟩

/-! ### the next limit ordinal -/

/-- The least limit ordinal above `x` (i.e. `x + ω`). -/
def nextLim (x : V) : V := least (fun ρ => IsLimit ρ ∧ x ∈ ρ)

theorem nextLim_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) : DT Γ (fun i => nextLim (u i)) := by
  unfold nextLim
  apply least_df
  definable

/-- `x + ω` as a union of the finite successor iterates. -/
def plusOmega (x : V) : V := un (repl (omega V) (app (omegaRec x succ)))

theorem plusOmega_df {Γ : Ctx V} {u : Γ.I → V} (du : DT Γ u) : DT Γ (fun i => plusOmega (u i)) := by
  unfold plusOmega
  definable

theorem mem_plusOmega : z ∈ plusOmega x ↔ ∃ n, n ∈ omega V ∧ z ∈ app (omegaRec x succ) n := by
  have df : T₁ (app (omegaRec x succ)) := by definable
  unfold plusOmega
  rw [mem_un]
  constructor
  · rintro ⟨y, hy, hzy⟩
    obtain ⟨n, hn, rfl⟩ := (mem_repl df).mp hy
    exact ⟨n, hn, hzy⟩
  · rintro ⟨n, hn, hz⟩
    exact ⟨_, (mem_repl df).mpr ⟨n, hn, rfl⟩, hz⟩

theorem ord_succIter (hx : Ord x) : ∀ n, n ∈ omega V → Ord (app (omegaRec x succ) n) := by
  apply omega_induction (fun n => Ord (app (omegaRec x succ) n)) (by definable)
  · rw [omegaRec_zero defSucc]; exact hx
  · intro n hn ih
    rw [omegaRec_succ defSucc hn]; exact ih.succ

theorem isLimit_plusOmega (hx : Ord x) : IsLimit (plusOmega x) ∧ x ∈ plusOmega x := by
  have hmem : x ∈ plusOmega x := by
    refine mem_plusOmega.mpr ⟨succ ∅, succ_mem_omega empty_mem_omega, ?_⟩
    rw [omegaRec_succ defSucc empty_mem_omega, omegaRec_zero defSucc]
    exact self_mem_succ x
  refine ⟨⟨?_, neEmpty_of_mem hmem, ?_⟩, hmem⟩
  · constructor
    · intro y hy z hz
      obtain ⟨n, hn, hyn⟩ := mem_plusOmega.mp hy
      exact mem_plusOmega.mpr ⟨n, hn, (ord_succIter hx n hn).mem_trans hyn hz⟩
    · intro y hy
      obtain ⟨n, hn, hyn⟩ := mem_plusOmega.mp hy
      exact (ord_succIter hx n hn).2 y hyn
  · intro y hy
    obtain ⟨n, hn, hyn⟩ := mem_plusOmega.mp hy
    have on := ord_succIter hx n hn
    refine mem_plusOmega.mpr ⟨succ n, succ_mem_omega hn, ?_⟩
    rw [omegaRec_succ defSucc hn]
    exact (on.mem hyn).succ_mem_of_mem on hyn

theorem nextLim_spec (hx : Ord x) :
    IsLimit (nextLim x) ∧ x ∈ nextLim x ∧ ∀ ρ, IsLimit ρ → x ∈ ρ → nextLim x ⊆ ρ := by
  have dp : D₁ (fun ρ : V => IsLimit ρ ∧ x ∈ ρ) := by definable
  obtain ⟨hρ, hxρ⟩ := isLimit_plusOmega hx
  obtain ⟨_, ⟨h1, h2⟩, h3⟩ :=
    least_spec (p := fun ρ : V => IsLimit ρ ∧ x ∈ ρ) dp ⟨_, hρ.1, hρ, hxρ⟩
  exact ⟨h1, h2, fun ρ hρ hxρ => h3 ρ hρ.1 ⟨hρ, hxρ⟩⟩

theorem nextLim_eq_plusOmega (hx : Ord x) : nextLim x = plusOmega x := by
  obtain ⟨hl, hm, hmin⟩ := nextLim_spec hx
  obtain ⟨hρ, hxρ⟩ := isLimit_plusOmega hx
  apply eq_of_subset_subset (hmin _ hρ hxρ)
  have step : ∀ n, n ∈ omega V → app (omegaRec x succ) n ∈ nextLim x := by
    apply omega_induction (fun n => app (omegaRec x succ) n ∈ nextLim x) (by definable)
    · rw [omegaRec_zero defSucc]; exact hm
    · intro n hn ih
      rw [omegaRec_succ defSucc hn]; exact hl.2.2 _ ih
  intro z hz
  obtain ⟨n, hn, hzn⟩ := mem_plusOmega.mp hz
  exact hl.1.mem_trans (step n hn) hzn

theorem nextLim_mono (hx : Ord x) (hy : Ord y) (h : x ⊆ y) : nextLim x ⊆ nextLim y := by
  obtain ⟨hl, hm, _⟩ := nextLim_spec hy
  exact (nextLim_spec hx).2.2 _ hl (hl.1.subset_mem hx hm h)

set_option linter.unusedVariables false in
theorem mem_nextLim_of_mem (hx : Ord x) (hy : y ∈ nextLim x) :
    y ⊆ x ∨ ∃ n, n ∈ omega V ∧ True :=
  .inr ⟨∅, empty_mem_omega, trivial⟩

theorem isLimit_nextLim (hx : Ord x) : IsLimit (nextLim x) := (nextLim_spec hx).1

theorem self_mem_nextLim (hx : Ord x) : x ∈ nextLim x := (nextLim_spec hx).2.1

/-! ### instantiating a definable binary operation -/

theorem DT.inst₂ {Γ : Ctx V} {F : Γ.I → V → V → V} {u v : Γ.I → V}
    (df : DT Γ.more.more (fun i => F i.1.1 i.1.2 i.2)) (du : DT Γ u) (dv : DT Γ v) :
    DT Γ (fun i => F i (u i) (v i)) := by
  refine DT.unique (p := fun i w => ∃ s, s = u i ∧ ∃ t, t = v i ∧ w = F i s t) ?_ ?_
  · apply DP.ex
    apply DP.and (.eq .last du.old.old)
    apply DP.ex
    apply DP.and (.eq .last dv.old.old.old)
    apply DP.eq DT.last.old.old
    exact (Weaken.reflCtx Γ).dropLast.dropLast.dropLast.opr (G := F) df
      (.inr ⟨_, .inl rfl, rfl⟩) (.inl rfl)
  · intro i w
    exact ⟨by rintro ⟨s, rfl, t, rfl, h⟩; exact h, fun h => ⟨u i, rfl, v i, rfl, h⟩⟩

theorem DP.inst₁ {Γ : Ctx V} {p : Γ.I → V → Prop} {u : Γ.I → V}
    (dp : DP Γ.more (fun i => p i.1 i.2)) (du : DT Γ u) :
    DP Γ (fun i => p i (u i)) := by
  have h : DP Γ (fun i => ∃ s, s = u i ∧ p i s) :=
    DP.ex (p := fun i s => s = u i ∧ p i s) (.and (.eq .last du.old) dp)
  exact h.congr (fun i => ⟨by rintro ⟨s, rfl, h⟩; exact h, fun h => ⟨u i, rfl, h⟩⟩)

/-! ### recursion along the ordinals -/

theorem graph_congr {f g : V → V} (h : ∀ x, x ∈ a → f x = g x) : graph a f = graph a g := by
  have e : (fun z : V => ∃ x, x ∈ a ∧ z = op x (f x)) = (fun z : V => ∃ x, x ∈ a ∧ z = op x (g x)) := by
    funext z
    apply propext
    constructor <;> rintro ⟨x, hx, e⟩ <;> exact ⟨x, hx, by rw [e, h x hx]⟩
  unfold graph repl
  exact congrArg (fun q : V → Prop => desc (fun b => ∀ z, z ∈ b ↔ q z)) e

/-- The part of a graph `g` with first coordinates in `x`. -/
def restrTo (g x : V) : V := sep g (fun p => ∃ y, y ∈ x ∧ ∃ z, p = op y z)

theorem restrTo_df {Γ : Ctx V} {u v : Γ.I → V} (du : DT Γ u) (dv : DT Γ v) :
    DT Γ (fun i => restrTo (u i) (v i)) := by
  unfold restrTo
  definable

theorem mem_restrTo {g p : V} : p ∈ restrTo g x ↔ p ∈ g ∧ ∃ y, y ∈ x ∧ ∃ z, p = op y z := by
  unfold restrTo
  exact mem_sep (by definable)

theorem restrTo_graph {f : V → V} (d : T₁ f) (h : x ⊆ a) : restrTo (graph a f) x = graph x f := by
  apply ext
  intro p
  rw [mem_restrTo, mem_graph d, mem_graph d]
  constructor
  · rintro ⟨⟨t, _, rfl⟩, y, hy, z, e⟩
    obtain ⟨rfl, _⟩ := op_inj e
    exact ⟨t, hy, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, h t ht, rfl⟩, t, ht, f t, rfl⟩

/-- The step function passed to `recVal`: only the earlier entries of the graph are visible. -/
def ordStep (F : V → V → V) (x g : V) : V := F x (restrTo g x)

/-- Recursion along the ordinals: `ordRec F α = F α (graph α (ordRec F))`. -/
def ordRec (F : V → V → V) (α : V) : V :=
  recVal (succ α) (fun u v => u ∈ v) (ordStep F) α

theorem ordRec_df {Γ : Ctx V} {F : Γ.I → V → V → V} {X : Γ.I → V}
    (df : DT Γ.more.more (fun i => F i.1.1 i.1.2 i.2)) (dx : DT Γ X) :
    DT Γ (fun i => ordRec (F i) (X i)) := by
  unfold ordRec
  apply recVal_df (A := fun i => succ (X i)) (S := fun _ u v => u ∈ v)
    (G := fun i => ordStep (F i)) (X := X)
  · exact succ_df dx
  · exact .mem DT.last.old .last
  · unfold ordStep
    exact DT.inst₂ (Γ := Γ.more.more) (F := fun i => F i.1.1) (u := fun i => i.1.2)
      (v := fun i => restrTo i.2 i.1.2)
      (df.move (Weaken.reflCtx Γ).dropLast.dropLast.more.more) DT.last.old
      (restrTo_df .last DT.last.old)
  · exact dx

theorem ordStep_local (F : V → V → V) (ha : TransSet a) :
    PredLocal a (fun u v => u ∈ v) (ordStep F) := by
  intro x hx u v e
  unfold ordStep
  have : restrTo u x = restrTo v x := by
    apply ext
    intro p
    rw [mem_restrTo, mem_restrTo]
    constructor
    · rintro ⟨hp, y, hy, z, rfl⟩
      exact ⟨(e y (ha x hx y hy) hy z).mp hp, y, hy, z, rfl⟩
    · rintro ⟨hp, y, hy, z, rfl⟩
      exact ⟨(e y (ha x hx y hy) hy z).mpr hp, y, hy, z, rfl⟩
  rw [this]

theorem defOrdStep {F : V → V → V} (hF : T₂ F) : T₂ (ordStep F) := by
  unfold ordStep
  definable

/-- The value of the recursion does not depend on the transitive bound. -/
theorem recVal_mem_bound_indep {F : V → V → V} (hF : T₂ F) (ha : TransSet a) (hab : a ⊆ b)
    (loca : PredLocal a (fun u v => u ∈ v) F) (locb : PredLocal b (fun u v => u ∈ v) F)
    (hx : x ∈ a) :
    recVal a (fun u v => u ∈ v) F x = recVal b (fun u v => u ∈ v) F x := by
  have dR : D₂ (fun u v : V => u ∈ v) := by definable
  obtain ⟨y, hy⟩ := (mem_wfOn a).solVal_exists dR hF loca hx
  rw [hy.recVal_eq (mem_wfOn a) loca]
  obtain ⟨g, hg, hxy⟩ := hy
  have hy' : SolVal b (fun u v => u ∈ v) F x y := by
    refine ⟨g, ?_, hxy⟩
    intro s t hst
    obtain ⟨hs, hp, he⟩ := hg s t hst
    exact ⟨hab s hs, fun z _ hzs => hp z (ha s hs z hzs) hzs, he⟩
  exact (hy'.recVal_eq (mem_wfOn b) locb).symm

theorem ordRec_eq {F : V → V → V} (hF : T₂ F) {α : V} (hα : Ord α) :
    ordRec F α = F α (graph α (ordRec F)) := by
  have dR : D₂ (fun u v : V => u ∈ v) := by definable
  have dS : T₂ (ordStep F) := defOrdStep hF
  have key : ∀ β, β ∈ α →
      ordRec F β = recVal (succ α) (fun u v => u ∈ v) (ordStep F) β := by
    intro β hβ
    have oβ : Ord β := hα.mem hβ
    exact recVal_mem_bound_indep dS oβ.succ.1
      (fun z hz => (hα.succ.mem_trans ((oβ.succ_mem_of_mem hα hβ)) hz))
      (ordStep_local F oβ.succ.1) (ordStep_local F hα.succ.1) (self_mem_succ β)
  have dv : T₁ (recVal (succ α) (fun u v => u ∈ v) (ordStep F)) := defRecVal _ dR dS
  have h1 : ordRec F α = app (recGraph (succ α) (fun u v => u ∈ v) (ordStep F)) α :=
    (app_recGraph dR dS (self_mem_succ α)).symm
  rw [h1, (mem_wfOn (succ α)).rec_eq dR dS (ordStep_local F hα.succ.1) (self_mem_succ α)]
  show F α (restrTo (graph (succ α) (recVal (succ α) (fun u v => u ∈ v) (ordStep F))) α) = _
  rw [restrTo_graph dv (Ord.self_subset_succ α)]
  exact congrArg (F α) (graph_congr (fun β hβ => (key β hβ).symm))

theorem defOrdRec {F : V → V → V} (hF : T₂ F) : T₁ (ordRec F) := by
  intro Γ X dx
  exact ordRec_df (F := fun _ => F) (hF DT.last.old .last) dx

theorem app_graph_ordRec {F : V → V → V} (hF : T₂ F) {α β : V} (hβ : β ∈ α) :
    app (graph α (ordRec F)) β = ordRec F β :=
  app_graph (defOrdRec hF) hβ

end
end Bk
