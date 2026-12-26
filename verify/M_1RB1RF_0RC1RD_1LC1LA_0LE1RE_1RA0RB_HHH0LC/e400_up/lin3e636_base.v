From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e525_depth lin3e548_count lin3e549_bounds lin3e550_first lin3e583_pass lin3e595_calls lin3e614_run lin3e617_lift lin3e617_path lin3e623_detail lin3e627_pending lin3e634_loop lin3e636_ports lin3e636_short lin3e91_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e525_depth lin3e548_count lin3e549_bounds lin3e617_path lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e595_calls lin3e550_first lin3e617_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e583_pass.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e634_loop lin3e623_detail lin3e627_pending.
Local Open Scope nat_scope.
Local Opaque clockAt lin3e629_hit.digitAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e634_pass.marked lin3e634_seed.next_input lin3e635_stream.beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_short lin3e636_ports lin3e617_lift lin3e221_loop lin3e525_depth lin3e548_count lin3e549_bounds lin3e550_first lin3e583_pass lin3e595_calls lin3e614_run lin3e617_path.
Local Open Scope nat_scope.
Theorem clock_flat n Fb R ds C g j t c x q w a p :
 let k:=level n in
 7<=k -> firstPrice k x -> clockAt ds (j+q)<=x -> 0<q ->
 lin3e617_lift.pending n Fb R ds C g j t c -> due ds (j+q) ->
 routeActions C g j q a p t a p w ->
 exists dst,c -[tm]->+ dst /\ lin3e617_lift.pending n Fb R ds C g (j+q) w dst.
Proof.
 intros k K X L Q (s & B & T & H) D V.
 destruct (calls_continue _ _ _ _ _ _ _ _ T _ _ _ _ _ _ D V) as (out & Path & Y).
 rewrite clock_ticks in L.
 destruct (regular_calls k _ _ x _ _ _ _ _ _ K X L B Path) as (z & Run & Call & E).
 pose proof (proj2 (ceiling_count n (callDate (clockAt ds j+ticks ds q))
    (Nat.le_trans _ _ _ (le_S _ _ (le_n 6)) K)
    (regular_limit k x (callDate (clockAt ds j+ticks ds q)) K X ltac:(unfold callDate;lia)))) as Room.
 assert (Non:0<ticks ds q) by (rewrite tick_scale;apply Nat.mul_pos_pos;[pose proof (Nat.pow_nonzero 4 (length ds) ltac:(lia));lia|lia]).
 remember (4*ticks ds q) as steps eqn:Eq in Run. destruct steps;[lia|].
 assert (J:callDate (clockAt ds j)+S steps=callDate (clockAt ds j+ticks ds q))
    by (unfold callDate;lia).
 destruct (run_flat n Fb R (callDate (clockAt ds j)) steps a p s a z c
   (earlier_room n (callDate (clockAt ds j)+S steps) (S (callDate (clockAt ds j+ticks ds q))) ltac:(rewrite J;lia) Room) Run H) as (dst & P & F).
 exists dst. split;[exact P|]. exists z. rewrite clock_ticks,E. rewrite J in F.
 exact (conj Call (conj Y F)).
Qed.
Definition clockState n D P g : visitState :=
 fun R j t c => lin3e617_lift.pending n (Fb1R (S n)) R D P g j t c.
Definition visitDate D j := callDate (clockAt D (S j)-1).
Theorem clock_visits n D P g m x :
 let k:=level n in
 7<=k -> firstPrice k x -> clockAt D m<=x -> due D m ->
 visits n (S (length D)) (visitDate D) P g m (clockState n D P g).
Proof.
 intros k K X L B.
 assert (U:forall i,i<=m -> clockAt D i<=x) by
   (intros i H;exact (Nat.le_trans _ _ _ (earlier_clock _ _ _ H) L)).
 split.
 - intros R j t c q a p w F G H T. exact (clock_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _ K X
    (U _ F) G H (paid_prefix D _ m F B) T).
 - split.
   + intros R j t c w C h s p q F G M E H T.
     exact (inner_request n D P g j t w s p R C h c x K X (U _ F) (paid_prefix D _ m F B) G M E H T).
   + split.
     * intros R j t c w C y u s p q F M E H T.
       exact (occupied_pending n D P g j t w s p R C y u c x K X (U _ F) (paid_prefix D _ m F B) M E H T).
     * intros R j t c F H. exact (pending_visit _ _ _ _ _ _ _ _ _ _ K X (U _ F) H (paid_prefix D _ m F B)).
Qed.
