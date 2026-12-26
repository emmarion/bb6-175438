From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_relay lin3e230_fire lin3e236_fresh lin3e236_turns lin3e236_deposit lin3e236_push lin3e237_affine lin3e237_amount.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e237_meet lin3e237_next lin3e223_cycle lin3e228_loop lin3e243_return lin3e228_two lin3e229_window lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ThirdLoop n N k i t m l Rt r z c :=
 let ka:=level n in
 exists rs a, length rs=m /\ rs<>[] /\
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 synced ka (last rs 0%Z) (Z.of_nat (N.to_nat a-2)) /\
 balance3 ka (last rs 0%Z) (Z.of_nat (N.to_nat a-2))=r /\
 Loop n N k i t l (runsZ (front3 ka) z Rt) (freshL rs (N.to_nat a)) c.
Theorem third_step n N k i t m l Rt r z z' c j w :
 let ka:=level n in
 lifts ka w -> 2*fourth fourMore k<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S m)<=17*j -> carries3 ka r z z' ->
 ThirdLoop n N k i t m l Rt r z c ->
 exists dst, c -[tm]->+ dst /\
 ThirdLoop n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t)
   (S (S m)) l Rt (scG lam3 (kap3K ka) r) z' dst.
Proof.
 intros ka W J V A L Asc (rs & a & Len & Ne & B & Sync & Bal & U).
 pose proof (proj2 U) as (I & _ & E & _).
 set (R:=runsZ (front3 ka) z Rt) in *.
 destruct (meet_third n N k i t l R rs (N.to_nat a) c j w (reenter3 _ _ B)
    Ne W (Nat.le_trans (2*thrice fourMore k) (2*fourth fourMore k) _ ltac:(unfold fourth,fourMore;lia) J) V A
    ltac:(rewrite Len;exact L) U) as (_ & H & Pass & mid & P & Meet).
 pose proof (window_next _ _ _ _ V ltac:(lia)) as V1.
 pose proof (window_next _ _ _ _ V1 ltac:(lia)) as V2.
 pose proof (window_next _ _ _ _ V2 A) as V3.
 destruct (carry_return n N k i t l rs (N.to_nat a) r mid j w z z' Rt
    ltac:(clear - I;unfold thrice,twice,fourMore;lia)
    ltac:(clear - E;unfold thrice,twice,fourMore,nextEight;lia)
    J V3 Ne H Pass Sync Bal Asc Meet)
    as (D & b & dst & Y & T & G & Q & R0).
 exists dst. split;[exact (progress_trans _ _ _ _ P Q)|].
 exists (after3 ka i t rs (N.to_nat a)),b.
 split;[exact (eq_trans D (f_equal S (f_equal S Len)))|].
 split;[intro Z0;fold ka in D;rewrite Z0 in D;discriminate|].
 exact (conj Y (conj T (conj G R0))).
Qed.
