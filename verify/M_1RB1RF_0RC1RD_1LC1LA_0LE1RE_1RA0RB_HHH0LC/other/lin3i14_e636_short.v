From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e279_rows lin3e41_tow lin3e42_fast lin3e521_scale lin3e529_join lin3e540_touch lin3e549_bounds lin3e550_first lin3e582_flow lin3e582_path lin3e615_cross lin3e615_edit lin3e617_lift lin3e617_path lin3e619_top lin3e626_close lin3e626_kind lin3e628_ratio lin3e629_hit lin3e629_loop lin3e633_law lin3e91_chain lin3i14_e626_kind lin3i14_e633_clock lin3i14_e633_law lin3i14_e633_odd lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e279_rows lin3e529_join lin3e540_touch lin3e549_bounds lin3e582_flow lin3e582_path lin3e617_path lin3e626_close lin3e91_chain lin3e628_ratio.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e615_cross lin3e615_edit lin3e20_zone lin3e41_tow lin3e42_fast lin3e550_first lin3e619_top lin3e617_lift lin3b2_rle lin3e521_scale.
Local Open Scope nat_scope.
Local Opaque child_size atDate lin3e525_bridge.freeAt newRows stableSize.
From L3 Require Import lin3e633_law lin3i14_e633_law lin3i14_e633_clock.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e629_hit lin3e629_loop lin3i14_e633_odd.
Local Open Scope nat_scope.
Local Opaque clockAt digitAt atDate lin3e525_bridge.freeAt lin3e578_head.rootCall lin3e570_row.rowIn lin3e570_lift.emptySlots.
Lemma plan_internal k Q s p R d ds row ss C h :
 let r:=atDate k Q in let A:=d::ds in let B:=row::ss in let e:=dbHeight C h in
 let q:=S (Pnx C) in
 dP d=upperP k -> shortPath d ds row ss r -> RegA C -> child_size A=q ->
 stableSize s p q -> suffix s p=den R 0inf ->
 exists rho,farPlan k Q s p R (Short rho) q (zoneT A B []) (newRows A B r e).
Proof.
 intros r A B e q D T G J H E.
 exists (contactDigit s 0 A B r).
 assert (U:shortInput s p (child_size A) e 0 R /\ contactScale s (child_size A) e=q).
 { rewrite J. destruct s;[destruct H as [Y _];contradiction| | |];
   exact (conj (conj H E) eq_refl). }
 rewrite <-(proj2 U). exact (by_short k Q s p R d ds row ss e 0 C D T G J (proj1 U)).
Qed.
Theorem inner_request n D P g j t w s p R C h c x :
 let k:=level n in let Fb:=Fb1R (S n) in let q:=S (Pnx C) in
 7<=k -> firstPrice k x -> clockAt D (S j)<=x -> due D (S j) ->
 RegA C -> stableSize s p q -> suffix s p=den R 0inf ->
 lin3e617_lift.pending n Fb R D P g j t c ->
 routeAt P (g j) true (dbHeight C h) t false (dvHeight C h) w ->
 exists rho Rt v dst,rho<4 /\ suffix (nextKind s rho) (nextSize s p q rho)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\
 lin3e617_lift.pending n Fb Rt D P g (S j) (paidRows v w) dst.
Proof.
 intros k Fb q K X L B G Size E H T.
 pose proof (response_exists _ _ _ _ _ _ T) as N.
 destruct (expose_request _ _ _ _ _ _ _ _ _ _ _ _ _ K X L H B T)
   as (mid & Path & z & a & F & Call & Step & U).
 destruct (open_plan _ _ _ _ _ _ Step) as (d & ds & row & ss & J & A & _ & -> & Y & ->).
 destruct (plan_internal k (callDate (clockAt D (S j)-1)) s p R d ds row ss C h
   J A G (same_child _ _ _ Y) Size E) as (rho & V).
 destruct (scheduled_return n D P g j w s p R (Short rho) q _ _ mid x K X L Call V U N F)
   as (_ & _ & Digit & Rt & v & dst & Tail & Band & Run & End).
 exists rho,Rt,v,dst. exact (conj (Digit rho eq_refl) (conj Tail (conj Band
    (conj (evstep_progress_trans _ _ _ _ Path Run) End)))).
Qed.
