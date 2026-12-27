import MMain

/-!
# Sanity checks on the statement (not used by the main theorem)
-/
set_option autoImplicit false
namespace Bk
noncomputable section
variable {V : Type} [ZF V]

/-- The stationarity clause has teeth: a weakly Mahlo cardinal (in the sense of `WeaklyMahlo`) is a
limit of regular uncountable cardinals. -/
theorem WeaklyMahlo.limit_of_regulars {κ : V} (h : WeaklyMahlo κ) :
    ∀ η : V, η ∈ κ → ∃ ρ : V, ρ ∈ κ ∧ η ∈ ρ ∧ RegularUncountable ρ := by
  intro η hη
  have hd : D₁ (fun y : V => η ∈ y) := by definable
  obtain ⟨ρ, hρ, hr⟩ := h.2 _ (club_tail h.1.1.1 h.1.2.2.1 hη)
  have := (mem_sep hd).mp hρ
  exact ⟨ρ, this.1, this.2, hr⟩

/-- The internal hypothesis implies the corresponding statement with external elementarity
(`Elementary`, the notion used by the upstream development for Berkeley cardinals). -/
theorem RankBerkeley.external {lam : V} (h : RankBerkeley lam) :
    ∀ α : V, α ∈ lam → ∀ β : V, Ord β → lam ⊆ β →
      ∃ j c : V, Elementary (Vof β) j ∧ CriticalAt j c ∧ α ∈ c ∧ c ∈ lam := by
  intro α hα β hβ hl
  obtain ⟨j, c, hj, hc, h1, h2⟩ := h.2.2 α hα β hβ hl
  exact ⟨j, c, hj.elementary, hc, h1, h2⟩

/-- The identity map of any set is internally elementary (so `IElem` is not degenerate). -/
theorem IElem_id (M : V) : IElem M (graph M (fun x => x)) := by
  have dt : T₁ (fun x : V => x) := fun d => d
  have hf : IsFun (graph M (fun x : V => x)) M M := isFun_graph dt (fun _ hx => hx)
  refine ⟨hf, fun φ _ s hs => ?_⟩
  have hs' : IsFun s (omega V) M := mem_funcs.mp hs
  have e : comp (graph M (fun x : V => x)) s = s := by
    refine (isFun_comp hf hs').ext hs' fun n hn => ?_
    rw [app_comp hn, app_graph dt (hs'.app hn)]
  rw [e]

end
end Bk

#print axioms Bk.WeaklyMahlo.limit_of_regulars
#print axioms Bk.IElem_id
