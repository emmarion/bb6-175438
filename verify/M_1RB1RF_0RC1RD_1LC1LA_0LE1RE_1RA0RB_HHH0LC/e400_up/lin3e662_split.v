From L3 Require lin3e11_inv lin3e20_zone lin3e34_tr lin3e41_tow lin3e570_row lin3e594_prefix lin3e594_row.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e11_inv lin3e570_row lin3e594_prefix lin3e594_row.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e525_bridge.freeAt rowIn present.
Definition remainderRuns d r u h G a b t R :=
 let P:=dP d in let gs:=gapsOf P (rowList d r u) in
 runsZ P ((skipn h gs++[G],a,b)::t) R.
Lemma cut_runs d r u h G a b t R :
 let P:=dP d in h<=u/2 ->
 runsZ P (lvOf P (rowList d r u,G,a,b)::t) R=
 runsZ P [(passGaps d r u h,None,None)] (remainderRuns d r u h G a b t R).
Proof.
 intros P H.
 assert (A:forall xs ys T,trailRuns (xs++ys) T=trailRuns xs (trailRuns ys T)).
 { induction xs;intros;[reflexivity|]. cbn [trailRuns app]. rewrite IHxs. reflexivity. }
 rewrite <-(front_row _ _ _ _ H). unfold remainderRuns,P.
 cbn [runsZ lvOf runsA runsB]. rewrite <-A,app_assoc,firstn_skipn. reflexivity.
Qed.
Local Transparent lin3e525_bridge.freeAt.
Local Opaque lin3e227_relay.balanceAt lin3e223_place.upperP.
