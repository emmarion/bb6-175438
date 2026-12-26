From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e514_deficit lin3e525_bridge lin3e525_depth lin3e548_count lin3e549_bounds lin3e550_first lin3e555_age lin3e578_head lin3e583_pass lin3e595_calls lin3e614_run lin3e617_path lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e595_calls lin3e514_deficit lin3e549_bounds lin3e550_first lin3e555_age lin3e578_head lin3e583_pass.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e525_bridge lin3e525_depth lin3e548_count lin3e614_run.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque firstPrice rootCall freeAt ageBase lin3e223_place.upperP lin3e540_touch.atDate.
From L3 Require Import lin3e617_path.
Local Open Scope nat_scope.
Lemma tick_scale ds q : ticks ds q=4^length ds*q.
Proof.
 induction ds as [|a s IH];[cbn [ticks length Nat.pow];lia|].
 cbn [ticks length Nat.pow]. rewrite IH. lia.
Qed.
Definition pending n Fb R ds C g j t c :=
 let k:=level n in
 exists s,rootCall k (clockAt ds j) s /\
 callers ds (upstairs k) (ageBase k) (List.tl s) C g j t /\
 freeAt n Fb R (callDate (clockAt ds j)) s c.
Theorem advance_calls n Fb R ds C g j t c x q w :
 let k:=level n in
 7<=k -> firstPrice k x -> clockAt ds (j+q)<=x -> 0<q ->
 pending n Fb R ds C g j t c -> due ds (j+q) ->
 routeActions C g j q false 0 t false 0 w ->
 exists dst,c -[tm]->+ dst /\ pending n Fb R ds C g (j+q) w dst.
Proof.
 intros k K X L Q (s & B & T & H) D V.
 destruct (calls_continue _ _ _ _ _ _ _ _ T _ _ _ _ _ _ D V) as (a & Path & Y).
 rewrite clock_ticks in L.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X L B Path) as (z & Run & Call & E).
 pose proof (proj2 (ceiling_count n (callDate (clockAt ds j+ticks ds q))
    (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K)
    (regular_limit k x (callDate (clockAt ds j+ticks ds q)) K X ltac:(unfold callDate;lia)))) as Room.
 assert (Non:0<ticks ds q) by (rewrite tick_scale;apply Nat.mul_pos_pos;[pose proof (Nat.pow_nonzero 4 (length ds) ltac:(lia));lia|lia]).
 remember (4*ticks ds q) as steps eqn:Eq in Run. destruct steps;[lia|].
 assert (J:callDate (clockAt ds j)+S steps=callDate (clockAt ds j+ticks ds q))
    by (unfold callDate;lia).
 destruct (run_flat n Fb R (callDate (clockAt ds j)) steps false 0 s false z c
   (earlier_room n (callDate (clockAt ds j)+S steps) (S (callDate (clockAt ds j+ticks ds q))) ltac:(rewrite J;lia) Room) Run H) as (dst & P & F).
 exists dst. split;[exact P|]. exists z. rewrite clock_ticks,E. rewrite J in F.
 exact (conj Call (conj Y F)).
Qed.
