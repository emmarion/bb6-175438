From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e41_tow lin3e530_ledger lin3e567_order lin3e570_row lin3e573_order lin3e594_pass lin3e664_prefix lin3e665_align.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR AP rowIn.
Lemma all_steps d r u :
 viable d r -> durable d r u -> (rowPrice d r u<=AP (dP d))%Z ->
 paidSteps d r u (S (u/2)).
Proof.
 intros (D & Sz & Cap & Lo) Long B i H.
 assert (U:u/2<=u) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
 pose proof (mark_order d r 0 0 u i D Cap (le_n _) ltac:(lia) ltac:(lia) ltac:(lia)) as A.
 pose proof (mark_order d r u i u (u/2) D Cap ltac:(lia) U (le_n _) ltac:(lia)) as C.
 change (valueAt d r u i<=rowPrice d r u)%Z in C.
 assert (Q:valueAt d r 0 0=r).
 { unfold valueAt,passAt. rewrite marker_zero by exact (proj1 (proj2 D)). reflexivity. }
 rewrite Q in A. pose proof (proj1 (proj2 (proj2 (proj2 D)))).
 split;[lia|apply Long;lia].
Qed.
