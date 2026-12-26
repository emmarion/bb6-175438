From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e230_cost lin3e34_tr lin3e41_tow lin3e525_tick lin3e526_scan lin3e558_quiet lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e582_route lin3e583_lift lin3e583_pass lin3e627_arrive.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma full_transfer depth d r rs g gf x t C a w :
 let P:=dP d in
 scanned d r rs -> lastPaid P r rs=x ->
 (4100<=g)%N -> route P x g -> (0<=thirdGap P gf)%Z ->
 transfers depth (Pnx P) (further P x g gf) t C a w ->
 transfers (S depth) P r (lvOf P (rs,sixGap P,Some g,Some gf)::t) C a w.
Proof.
 intros P B <- F L A V. pose proof (proj2 (proj2 B)) as E.
 unfold P in *. rewrite E in L,V.
 exact (deeper _ d _ _ _ _ _ _ _ _ _ (conj B (conj (conj eq_refl F) (conj L A))) V).
Qed.
Lemma before_transfer depth d r h G z a p t C b w :
 h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 transfers depth (Pnx (dP d)) (sentAt d r h G) t C b w ->
 exists s,routeActions (dP d) (rowIn d r) h 3 a p z a p s /\
  transfers (S depth) (dP d) (rowIn d r (h+3)) s C b w.
Proof.
 intros H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (row_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (Cost:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 exists s. split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|].
 rewrite Z0. exact (full_transfer _ d _ _ _ _ _ _ _ _ _ Q (proj1 (price_position d r (h+3) M)) Cost L B V).
Qed.
