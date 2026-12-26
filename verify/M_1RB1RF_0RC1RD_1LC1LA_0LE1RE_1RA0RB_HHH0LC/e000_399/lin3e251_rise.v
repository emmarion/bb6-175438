From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e236_fresh lin3e236_turns lin3e236_push.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e223_cycle lin3e228_loop lin3e243_affine lin3e228_two lin3e229_window lin3e244_cap lin3e244_loop lin3e244_two lin3e245_window lin3e245_test lin3e245_rise lin3e245_path lin3e38_up lin3e251_loaded lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem rise_again n N k i t m l Rt r h u rs a c j w w' :
 let ka:=level n in let z:=fill3 ka r u rs a in
 lifts ka w -> lifts3 ka w' -> 2*thrice fourMore (twelve fourMore k)<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 5+length rs+u<=h -> (p4 (odd4 n)<=Z.of_nat a)%Z ->
 Stack3 n N k i t m l Rt r h u (freshL rs a) c ->
 aligned3 ka (shift3 ka (3+u) r) z /\ passes3 ka w' (shift3 ka (3+u) r) z /\
 length (rsOf z)=S (S (length rs)) /\
 exists dst, c -[tm]->+ dst /\
 rise4 ka N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t)
   (6+m) l Rt (shift3 ka (3+u) r) z a w dst.
Proof.
 intros ka z W W' J V A L D Y H.
 set (st:=start3 ka r u rs a).
 pose proof (proj1 H) as F.
 destruct (fill3_guards n rs r h u a w' D F W' Y (proj1 (proj2 H))) as (Pass & Fund).
 assert (K:2*twelve fourMore k<=N) by (unfold twelve,eight,fourth,thrice,twice,fourMore in J |- *;lia).
 assert (I:2*fourth fourMore k<=N) by (unfold twelve,eight,fourth,thrice,twice,fourMore in K |- *;lia).
 destruct (stack3_step n N k i t m l Rt r h u (freshL rs a) c (12+j) w W I V
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change (length rs+u<=h);lia)
   Logic.I H) as (mid & Q & S0a).
 assert (T:waiting st) by exact Logic.I.
 pose proof (start3_length ka r u rs a) as Len. fold st in Len.
 pose proof (zone_window ka i t (11+j) V ltac:(lia)) as V1.
 destruct (stack3_two n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t)
    (S (S m)) l Rt r h (S u) st mid (4+j) w W K V1 ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(rewrite Len;lia) T S0a)
    as (_ & M & mid' & P & O).
 pose proof (zone_window _ _ _ (7+j) V1 ltac:(lia)) as V2.
 pose proof (zone_window _ _ _ (3+j) V2 ltac:(lia)) as V3.
 assert (Z0:length (rsOf z)=S (S (length rs))) by exact (eq_trans M (f_equal S Len)).
 destruct (fourth_rise n N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t)
    (6+m) l Rt r h (3+u) z a mid' j w w' W J V3 A L ltac:(rewrite Z0;lia) Pass Fund O)
    as (dst & Run & R).
 split;[exact (proj1 (proj2 O))|]. split;[exact Pass|]. split;[exact Z0|].
 exists dst. exact (conj (progress_trans _ _ _ _ Q (progress_trans _ _ _ _ P Run)) R).
Qed.
