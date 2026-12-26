From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e525_bridge lin3e525_depth lin3e540_touch lin3e548_count lin3e549_bounds lin3e550_first lin3e595_calls lin3e617_lift lin3e617_path lin3e619_top lin3e627_arrive lin3e627_lift lin3e627_root.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem pending_visit n Fb R ds C g j t c x :
 let k:=level n in let Q:=callDate (clockAt ds (S j)-1) in
 7<=k -> firstPrice k x -> clockAt ds (S j)<=x ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (S j) ->
 exists dst z,c -[tm]->* dst /\ freeAt n Fb R Q z dst /\
 transfers (S (length ds)) (upperP k) (atDate k Q) z C (g j) t.
Proof.
 intros k Q K X L (s & B & T & H) D.
 destruct (reach_row _ _ _ _ _ _ _ _ true 0 T D) as (q & w & Eq & Path & Step).
 set (h:=clockAt ds j+q) in *.
 assert (F:h<=x) by lia.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X F B Path) as (z & Run & Call & E).
 rewrite <-E in Step.
 pose proof (regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as J.
 pose proof (transfer_root _ _ _ _ _ _ _ K Call J Step) as Full.
 pose proof (proj2 (ceiling_count n _ (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K) J)) as Room.
 assert (W:callDate (clockAt ds j)+4*q=callDate h) by (unfold h,callDate;lia).
 destruct (run_prefix n Fb R (callDate (clockAt ds j)) (4*q) 0 s z c
    (earlier_room n (callDate (clockAt ds j)+4*q) (S (callDate h)) ltac:(rewrite W;lia) Room) Run H)
    as (dst & P & S0).
 exists dst,z. unfold Q. replace (clockAt ds (S j)-1) with h by lia.
 rewrite W in S0. exact (conj P (conj S0 Full)).
Qed.
