From BusyCoq Require TM.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone lin3e38_lvl lin3e108_l1 lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e675_drop lin3e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e717_lean lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e718_object lin3e718_middle lin3e93_sweep.
Local Open Scope nat_scope.
Lemma strip_lean n k u B q c p gs :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 let x:=valueAt d r u h in
 7<=k -> rootDate k<=u -> 0<length gs -> Forall (taggedGap P) gs ->
 64<=q -> q+P+5+length gs<=limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 reading n P q (leanRear d r u h p (trailRuns gs B)) c ->
 exists dst,c -[tm]->* dst /\ reading n P (q+P+4+length gs) B dst.
Proof.
 intros d r h P x K U J T Q V E D A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (lean_middle k u (S (S q+j)) p K U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (lean_end_bounds k u (q+P+2) K U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold d r h P x in Z0. lia. }
 destruct (sweep_unit n P q c (sixGap P::leanGs p j t) p _ gs B (q+P+2)
    L ltac:(lia) ltac:(lia) ltac:(lia) J T Out
    (fun s H=>lean_train P p q s t L F Q ltac:(lia) H Z1 G) A) as (dst & Run & R).
 exists dst. replace (q+P+4+length gs) with (q+P+2+2+length gs) by lia. exact (conj Run R).
Qed.
