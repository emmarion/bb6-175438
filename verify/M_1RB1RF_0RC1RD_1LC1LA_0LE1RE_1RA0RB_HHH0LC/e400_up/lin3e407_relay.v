From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3c3_marker.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e203_ret lin3e36_resK lin3e115_entry lin3e137_cnt lin3e221_place lin3e221_loop lin3e223_place lin3e223_token lin3e223_lower lin3e223_cycle lin3e368_origin lin3e369_relay lin3e370_prime lin3e367_join lin3e366_join lin3e359_end lin3e368_regular lin3e360_open lin3e370_gap lin3e367_place lin3e228_loop lin3e370_initial lin3e38_fin lin3e34_tr lin3e227_upper lin3e370_entry lin3e96_ind lin3e407_train lin3e407_ledger lin3e407_stack lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition stable_start_tag n Fb r d lim src :=
 let ka:=level n in let z:=depthD ka in
 exists f w c, (tagged lim (d-power (next_size (P0K ka))-power z) f /\
  2*p4 z<=Z.of_nat w<=120*p4 z)%Z /\ src -[tm]->+ c /\
 slot n false 7 2 (Placed w) (Lres (S n) Fb) (mk6 *> end_train z f r) c.
Theorem initial_slot_tag n Fb r d lim src a nn k0 u k :
 let ka:=level n in
 regularTests ka a nn k0 u k -> regularBudget ka d ->
 regular_stack_tag (S n) Fb r d lim src -> stable_start_tag n Fb r d lim src.
Proof.
 intros ka (I & A & F & J & G & T & E & W & X & Y) D Stack.
 pose proof (return_to_train_tag (S n) _ _ _ _ _ nn a k0 u k I F ltac:(lia) A G T E W Stack) as Up.
 destruct (both_bounds_tag (S n) _ _ _ _ _ _ I G T E D Up) as (y & f & (Bounds & Far) & Run).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (range_placement ka 12 1 y _ K Y (proj1 (wideD ka)) Bounds) as M.
 assert (B:i6K ka (a+4)=12) by (unfold i6K;lia).
 assert (U:i4K ka (a+4)=10) by (unfold i4K;lia).
 rewrite <-B in Y. rewrite <-U in X.
 destruct (place_return ka nn (a+4) 1 (N.of_nat y) (from_index (S n) Fb 14)
    (end_train (depthD ka) f r) K F ltac:(lia) X Y (return_room _ _ (proj1 Bounds)))
    as (_ & c & Path & State).
 rewrite B in State. rewrite Nat2N.id in Path.
 unfold postD in Run. rewrite (before14 (S n) Fb _ B) in Run.
 exists f,(lowerGap ka 12 1 (N.of_nat y)),c. split;[exact (conj Far M)|].
 split;[exact (progress_trans _ _ _ _ Run Path)|].
 unfold slot. fold ka. split;[unfold firstIndex,origin;lia|].
 split;[pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia|].
 replace (pairBase ka false 7) with (a+4+2) by (unfold pairBase,firstIndex,origin;lia).
 exact State.
Qed.
Definition firstRelay_tag n Fb r d lim src :=
 let ka:=level n in let z:=depthD ka in
 exists f y dst,
 (tagged lim (d-power (next_size (P0K ka))-power z) f /\
 p4 z<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 z /\
 Z.of_nat y<MRof (upperP ka) (M2K ka))%Z /\
 ~UpInv ka (trainRow ka y) /\ src -[tm]->+ dst /\
 RelayAt n false 14 12 1 (Lres (S n) Fb)
   (nextRear ka y (mk6 *> end_train z f r)) dst.
Theorem initial_relay_tag n Fb r d lim src nn :
 let ka:=level n in
 i0K ka<=10 -> fitsK ka nn -> pairBase ka false 6+18<=nn ->
 gates ka 12 1 -> gates ka 20 3 ->
 stable_start_tag n Fb r d lim src -> firstRelay_tag n Fb r d lim src.
Proof.
 intros ka I F J A T (f & w & c & (Far & L & U) & Run & Slot).
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (I0:i0K ka+2<=firstIndex false 6) by (change (i0K ka+2<=12);lia).
 assert (J0:2*(6+8)<=cntA (S n) false) by
  (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 destruct (prime n false 6 nn 1 w _ _ c (depthD ka) I0 J0 F J A T (proj1 (wideD ka)) L Slot)
  as (s & m & dst & C & (Lower & Bill) & Step & Relay).
 pose proof (remainder_bound ka 12 1 w s m (depthD ka) K A C U) as Upper.
 destruct (early_guard _ _ K Upper) as (Short & Bad).
 exists f,(remainderAt ka 12 1 w s),dst.
 exact (conj (conj Far (conj Lower (conj Upper Short)))
    (conj Bad (conj (progress_trans _ _ _ _ Run Step) Relay))).
Qed.
Theorem regular_relay_tag n Fb r d lim src a nn k0 u k :
 let ka:=level n in
 regularTests ka a nn k0 u k -> regularBudget ka d ->
 fitsK ka (pairBase ka false 6+18) -> window ka 12 1 2 ->
 regular_stack_tag (S n) Fb r d lim src -> firstRelay_tag n Fb r d lim src.
Proof.
 intros ka T B F W Stack.
 pose proof (initial_slot_tag n Fb r d lim src a nn k0 u k T B Stack) as Start.
 pose proof (window_checks ka 12 1 2 ltac:(unfold ka,level;lia) W) as C.
 pose proof T as (_ & A & _).
 exact (initial_relay_tag n Fb r d lim src _ ltac:(fold ka;lia) F (le_n _)
    (proj1 (C 0 ltac:(lia))) (proj1 (C 1 ltac:(lia))) Start).
Qed.
