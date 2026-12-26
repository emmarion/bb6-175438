From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_relay lin3e236_fresh lin3e236_turns lin3e236_push lin3e238_guard.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e243_place lin3e223_cycle lin3e228_loop lin3e243_return lin3e243_affine lin3e228_two lin3e229_window lin3e243_range lin3e243_cycle lin3e244_two lin3e244_five lin3e245_window lin3e245_guard lin3e245_rise lin3e239_band lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition twelve f x := eight f (fourth f x).
Theorem rise_path n N k i t m l Rt r h a c j w w' :
 let ka:=level n in let z:=both3 ka r a in
 lifts ka w -> lifts3 ka w' -> 2*thrice fourMore (twelve fourMore k)<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 6<=h -> series3 ka r h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 ThirdLoop n N k i t m l Rt (shift3 ka 1 r) (zone3 ka (freshL [] a)) c ->
 exists dst, c -[tm]->+ dst /\
 rise4 ka N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t)
   (6+m) l Rt (shift3 ka 4 r) z a w dst.
Proof.
 intros ka z W W' J V A L D F Y H.
 set (b:=shift3 ka 1 r).
 set (st:=post3 ka b a).
 pose proof (initial_front n b a) as Step.
 assert (Guard:allows3 ka b) by exact (F 1 ltac:(lia)).
 assert (Act:carries3 ka b (zone3 ka (freshL [] a)) (zone3 ka st)).
 { intro X. exact (proj1 (Step X Y Guard)). }
 assert (K:2*twelve fourMore k<=N) by (unfold twelve,eight,fourth,thrice,twice,fourMore in J |- *;lia).
 assert (I:2*fourth fourMore k<=N) by (unfold twelve,eight,fourth,thrice,twice,fourMore in K |- *;lia).
 destruct (third_step n N k i t m l Rt b _ _ c (12+j) w W I V
    ltac:(lia) ltac:(lia) Act H) as (mid & Q & S0a).
 destruct (seed3 ka r h a ltac:(lia) F (proj2 (Step 0%N Y Guard))) as (T & Len & U).
 fold b st in T,Len,U.
 pose proof (zone_window ka i t (11+j) V ltac:(lia)) as V1.
 destruct (stack3_two n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t)
    (S (S m)) l Rt r h 2 st mid (4+j) w W K V1 ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(rewrite Len;lia) T (conj F (conj U S0a)))
    as (_ & M & mid' & P & O).
 pose proof (zone_window _ _ _ (7+j) V1 ltac:(lia)) as V2.
 pose proof (zone_window _ _ _ (3+j) V2 ltac:(lia)) as V3.
 destruct (front_guards n r h 2 b a w' D F W' (proj1 (allows_range _ _ Guard)) Y U)
    as (Pass & Fund).
 assert (Z0:length (rsOf z)=2) by exact (eq_trans M (f_equal S Len)).
 destruct (fourth_rise n N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t)
    (6+m) l Rt r h 4 z a mid' j w w' W J V3 A L ltac:(rewrite Z0;lia) Pass Fund O)
    as (dst & Run & R).
 exists dst. exact (conj (progress_trans _ _ _ _ Q (progress_trans _ _ _ _ P Run)) R).
Qed.
