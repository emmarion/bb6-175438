From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e536_flow lin3e41_tow lin3e42_fast lin3e537_cross lin3e570_row lin3e570_slots lin3e570_lift lin3e570_ready lin3e570_chain lin3e583_pass lin3e583_block lin3e583_chain lin3e261_birth lin3e614_save lin3e614_seed lin3e614_gate.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_route d r v f z a p :
 let P:=dP d in let u:=sentAt d r 5 (N.of_nat v) in let x:=childClock d r 0 in
 RegA P -> dP f=Pnx P -> RegA (dP f) -> loneAdmission f x ->
 (forall i,i<=1 -> routePaid d r i) -> wideCredit P v ->
 emptySlots d r 5 (N.of_nat v) z [] ->
 seedRoom f u /\ ~narrowSeed (Pnx P) u /\
 exists w,routeActions P (rowIn d r) 5 8 a p z a p w /\
 overRow d r 1 w (merged (Pnx P) x u).
Proof.
 intros P u x R E RF A L Y T.
 destruct (wide_child d r v f z a p R E RF (proj1 (proj1 A)) (L 0 ltac:(lia)) Y T)
   as (U & N & s & Run & Slots).
 pose proof (paid_merge f u x a p U A) as C. rewrite E in C.
 destruct (route_one d r 0 s _ a p a p _ R L Slots C) as (w & W & V).
 split;[exact U|]. split;[exact N|]. exists w. split;[|exact V].
 exact (route_join P (rowIn d r) 5 4 4 a p z a p s a p w Run W).
Qed.
