From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e17_abs lin3e17_val lin3e0_fastphi lin3e22_aend.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma absorbed_size p : (1<=p)%nat -> forall q T w G v g,
 (2<=q)%nat -> absF q T w G (dtsN p)=Some (v,g) -> length v=(q+p)%nat.
Proof.
 induction p as [|m IH];[lia|]. intros _ q T w G v g H.
 cbn [dtsN absF]. destruct (_ && _)%bool;[|discriminate].
 destruct (landF _ _) as [z|] eqn:E;[|discriminate].
 destruct m.
 - cbn [dtsN absF]. intro A. injection A as <- _.
   pose proof (proj1 (proj2 (Land_props _ _ _ H (landF_ok _ _ _ H E)))). lia.
 - intro A. pose proof (IH ltac:(lia) (S q) _ _ _ _ _ ltac:(lia) A). lia.
Qed.
Lemma last_fund m : (3<=m)%nat ->
 62+3*N.of_nat (S (S m)+S m)<=6*LpN m.
Proof.
 intro H. induction m as [|m IH];[lia|].
 destruct (Nat.eq_dec m 2) as [->|N];[vm_compute;discriminate|].
 specialize (IH ltac:(lia)). rewrite LpN_S. lia.
Qed.
Theorem enough_cells p w T n G v g :
 (4<=p)%nat -> absF (S p) T w G (dtsN p)=Some (v,g) ->
 62<=n+cellsW w+absQ G (dtsN p)-cellsW v.
Proof.
 intros P E. pose proof (absorbed_size p ltac:(lia) (S p) _ _ _ _ _ ltac:(lia) E) as L.
 pose proof (cellsW_le3 v) as C. rewrite L in C.
 destruct p as [|[|m]];try lia.
 pose proof (last_fund (S m) ltac:(lia)) as A.
 cbn [dtsN absQ]. rewrite LpF_eq. lia.
Qed.
