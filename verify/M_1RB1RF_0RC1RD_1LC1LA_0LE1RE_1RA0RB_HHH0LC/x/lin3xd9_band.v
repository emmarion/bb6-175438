From L3 Require lin3e134_tok lin3e224_class lin3e308_factor lin3e308_gate lin3e308_test lin3e35_kap lin3e368_origin lin3e525_relay lin3e699_bound lin3e699_guard lin3e699_pin lin3e699_space lin3e701_range lin3e787_stop lin3e83_law lin3e89_climb lin3e89_tokj lin3e92_crossz lin3e92_inv.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e92_crossz lin3e92_inv lin3e308_factor lin3e89_climb lin3e89_tokj lin3e134_tok lin3e35_kap lin3e83_law lin3e224_class lin3e308_gate lin3e308_test lin3e368_origin lin3e525_relay.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK P0K lin3e137_cnt.cntA lin3e696_room.lastRoom.
From L3 Require Import lin3e699_guard.
Local Open Scope Z_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e92_inv lin3e308_factor lin3e699_bound lin3e699_space lin3e699_pin lin3e701_range lin3e787_stop.
Local Open Scope Z_scope.
From L3 Require Import lin3v04_band lin3xd9_head lin3e774_residue lin3e772_index.
Local Open Scope Z_scope.
(* lin3xd9_band: from two linear tests on the amount behind the merged token to the window of mergeAim, every k. *)
Lemma merge_alg a u z A : 1024<=a -> 0<=u<=a -> 0<=z ->
 3*A=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 ->
 160160*(5*z+2)<=33000*a -> 13*a<=64*(5*z+2) ->
 A<=33*(16*(a*a*a*a)) /\ 65*(16*(a*a*a*a))<2*A.
Proof.
 intros Ha Hu Hz HA Lo Hi.
 destruct (edge_pos a u z A Ha Hu Hz HA) as (P3 & P4 & P5 & P6 & P7).
 set (Y:=5*z+2) in *.
 assert (H1:a*a*a*(160160*Y)<=a*a*a*(33000*a)) by (apply Z.mul_le_mono_nonneg_l;[exact P3|exact Lo]).
 assert (H2:a*a*(160160*Y)<=a*a*(33000*a)) by (apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;lia|exact Lo]).
 assert (H3:a*a*a*(13*a)<=a*a*a*(64*Y)) by (apply Z.mul_le_mono_nonneg_l;[exact P3|exact Hi]).
 assert (H4:a*a*(13*a)<=a*a*(64*Y)) by (apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;lia|exact Hi]).
 assert (H5:0<=a*Y) by (apply Z.mul_nonneg_nonneg;unfold Y;lia).
 replace (a*a*a*(160160*Y)) with (160160*(a*a*a*Y)) in H1 by ring.
 replace (a*a*a*(33000*a)) with (33000*(a*a*a*a)) in H1 by ring.
 replace (a*a*(160160*Y)) with (160160*(a*a*Y)) in H2 by ring.
 replace (a*a*(33000*a)) with (33000*(a*a*a)) in H2 by ring.
 replace (a*a*a*(13*a)) with (13*(a*a*a*a)) in H3 by ring.
 replace (a*a*a*(64*Y)) with (64*(a*a*a*Y)) in H3 by ring.
 replace (a*a*(13*a)) with (13*(a*a*a)) in H4 by ring.
 replace (a*a*(64*Y)) with (64*(a*a*Y)) in H4 by ring.
 assert (Zy:z<=Y) by (unfold Y;lia).
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *.
 set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. clearbody q3 q2 q1 d4 d3 Y. split;lia.
Qed.
Definition mergeBandY k Y := 160160*Y<=33000*2^pK k /\ 13*2^pK k<=64*Y.
Theorem merge_window k i j : (3<=k)%nat -> (2<=j)%nat -> expOK i j -> mergeBandY k (Yq k i j) ->
 0<=mergeAim k (remT k i j) /\ 2*mergeAim k (remT k i j)<scale (PK k).
Proof.
 intros K J E (Lo & Hi).
 destruct (deficit_Y k i j K J E) as (z & U & Z0 & H3 & H4). rewrite U in Lo,Hi.
 pose proof (merge_alg _ _ z _ (proj1 (A_big k K)) (u_le k K) Z0 H3 Lo Hi) as (A & B).
 rewrite <-H4 in A,B. change (deficit k i j) with (chargeAt (PK k) (remT k i j)) in A,B.
 unfold mergeAim. unfold scale in *. lia.
Qed.
