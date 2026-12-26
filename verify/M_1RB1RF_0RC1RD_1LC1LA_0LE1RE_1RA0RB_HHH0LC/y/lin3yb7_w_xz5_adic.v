(* lin3yb7_w_xz5_adic (stage lin3xz5): THE LINE'S ROW PRICES ARE IN lin3xz3_num.adicAt.
     deck_adicAt : any deck with the size, factor and shift of row i, i + 5 <= k, any start, a date far enough (lin3yb7_w_xz5_price.farAt; every line row has it, date_far);
     line_adicAt : the same at the line's own date.   No level cap, no width. *)
From L3 Require lin3yb7_w_xz3_adic lin3xz3_num lin3yb7_w_xz5_price lin3yb1_date lin3e570_row lin3e39_inst lin3e38_lvl.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e41_tow.
Local Open Scope nat_scope.
Local Notation lU := lin3yb1_date.lU.
Section Deck.
Variables (k i:nat) (d:ldat) (r:Z).
Hypothesis K : 7<=k.
Hypothesis I : i+5<=k.
Hypothesis Ld : LvD d.
Hypothesis El : dlam d=lin3e39_inst.lamT (S i).
Hypothesis Ek : dkap d=lin3e39_inst.kapT k (S i).
Hypothesis Ep : dP d=lin3e38_lvl.PL k (S (S i)).
Theorem deck_adicAt u : lin3yb7_w_xz5_price.farAt k i u -> lin3xz3_num.adicAt (dP d) (lin3yb7_w_xz3_adic.floorR k i) (lin3e570_row.rowPrice d r u).
Proof. intro F. unfold lin3yb7_w_xz5_price.farAt in F. apply lin3yb7_w_xz3_adic.row_adicAt2;try assumption;lia. Qed.
Corollary line_adicAt m : 49<=lU k m (k-5) -> lin3xz3_num.adicAt (dP d) (lin3yb7_w_xz3_adic.floorR k i) (lin3e570_row.rowPrice d r (lU k m i)).
Proof. intro T. exact (deck_adicAt _ (lin3yb7_w_xz5_price.date_far k m i K I T)). Qed.
End Deck.
Definition all := (@deck_adicAt,@line_adicAt).
Print Assumptions all.
