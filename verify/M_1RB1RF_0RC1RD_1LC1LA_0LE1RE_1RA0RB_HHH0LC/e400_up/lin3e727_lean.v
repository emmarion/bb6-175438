From BusyCoq Require TM.
From L3 Require lin3e108_l1 lin3e20_zone lin3e223_place lin3e227_upper lin3e38_lvl lin3e437_six lin3e525_tick lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e675_drop lin3e714_train lin3e715_saved lin3e716_rear lin3e726_lean lin3e726_paid lin3e727_middle lin3e727_object lin3e93_sweep lin3e9_unit lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone lin3e38_lvl lin3e108_l1 lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e675_drop lin3e714_train lin3e715_saved lin3e716_rear lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e726_paid lin3e726_lean lin3e727_middle lin3e727_object lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper.
Lemma second_strip_lean n f k u B q c p gs :
 let d:=secondD k in let r:=initialUpper k in let h:=wideMarker d r u in let P:=(Pnx (upperP k)) in
 let x:=valueAt d r u h in
 7<=k -> horizonX k<=u -> 0<length gs -> Forall (taggedGap P) gs ->
 64<=q -> q+P+5+length gs<=limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 scanning n 10 f P q (leanRear d r u h p (trailRuns gs B)) c ->
 exists dst,c -[tm]->* dst /\ scanning n 10 false P (q+P+4+length gs) B dst.
Proof.
 intros d r h P x K U J T Q V E D A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 2 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (second_lean_middle k u (S (S q+j)) p K U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (second_lean_end k u (q+P+2) K U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold d r h P x in Z0. lia. }
 destruct (scan_unit n 10 f P q c (sixGap P::leanGs p j t) p _ gs B (q+P+2)
    ltac:(lia) L ltac:(lia) ltac:(lia) ltac:(lia) J T Out
    (fun s H=>short_train 10 f P p q s t ltac:(lia) L F Q ltac:(lia) H Z1 G) A) as (dst & Run & R).
 exists dst. replace (q+P+4+length gs) with (q+P+2+2+length gs) by lia. exact (conj Run R).
Qed.
