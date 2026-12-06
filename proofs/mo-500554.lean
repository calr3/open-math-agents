import OMAStatements.S_mo_500554

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_500554.main := by
  intro A B C _ _ _ _ R U F F' adj _ h
  have hepi : ∀ X : B, Epi (adj.counit.app X) := fun X => epi_of_isColimit_cofork (h X)
  have : ∀ X : A, Epi ((Functor.whiskerLeft R adj.counit).app X) := fun X => hepi (R.obj X)
  exact NatTrans.epi_of_epi_app _
