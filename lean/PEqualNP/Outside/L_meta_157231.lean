import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157231 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057370699693824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 10]⟩], 11⟩,
    by intro g hg; simp at hg; rcases hg with h | h | h | h | h | h <;> subst h <;> simp,
    by decide, by decide +kernel⟩
