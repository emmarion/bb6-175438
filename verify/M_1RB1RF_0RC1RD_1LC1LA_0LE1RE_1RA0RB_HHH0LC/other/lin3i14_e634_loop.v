From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e550_first lin3e615_edit lin3e617_lift lin3e617_path lin3e626_kind lin3e631_shape lin3e633_edit lin3e633_law lin3e634_expose lin3e634_pass lin3e91_chain lin3i14_e626_kind lin3i14_e633_clock lin3i14_e633_law lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e617_path lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e615_edit lin3e20_zone lin3e550_first lin3e617_lift lin3b2_rle lin3e631_shape.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e633_law lin3i14_e633_law lin3e633_edit lin3i14_e633_clock lin3e634_pass lin3e634_expose.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall paidRows evenReady.
Theorem occupied_pending n D C g j t w s p R P y u c x :
 let k:=level n in let Fb:=Fb1R (S n) in let q:=PEof P in
 7<=k -> firstPrice k x -> clockAt D (S j)<=x -> due D (S j) ->
 evenReady s p q -> suffix s p=den R 0inf ->
 lin3e617_lift.pending n Fb R D C g j t c ->
 marked C (g j) t P y u w ->
 exists Rt v dst,suffix (evenKind s) (evenWidth s p q)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\
 lin3e617_lift.pending n Fb Rt D C g (S j) (paidRows v w) dst.
Proof.
 intros k Fb q K X L B G E H T.
 assert (N:w<>[]) by (destruct T as (ds & ss & _ & _ & ->);apply refill_nonempty).
 destruct (expose_marker _ _ _ _ _ _ _ _ _ _ _ _ _ _ K X L H B T)
   as (mid & z & a & Path & F & Call & (ds & ss & U & -> & ->) & J).
 destruct (scheduled_return n D C g j w s p R Occupied q _ _ mid x K X L Call
    (by_marker _ _ _ _ _ ds ss P y u G E U) J N F)
   as (_ & _ & _ & Rt & v & dst & Tail & Band & Run & End).
 exists Rt,v,dst. exact (conj Tail (conj Band (conj (evstep_progress_trans _ _ _ _ Path Run) End))).
Qed.
