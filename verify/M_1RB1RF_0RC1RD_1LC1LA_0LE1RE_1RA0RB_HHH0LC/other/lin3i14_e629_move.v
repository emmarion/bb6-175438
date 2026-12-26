From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e42_fast lin3e521_scale lin3e540_touch lin3e549_bounds lin3e550_first lin3e595_calls lin3e615_edit lin3e617_lift lin3e617_path lin3e619_top lin3e626_clock lin3e626_kind lin3e626_leaf lin3e628_ratio lin3e629_hit lin3e629_resume lin3e91_chain lin3e93_sweep lin3i14_e626_kind lin3i14_e628_ratio lin3i14_e629_hit lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop lin3e540_touch lin3e549_bounds lin3e617_path lin3e626_clock lin3e91_chain lin3e628_ratio lin3i14_e628_ratio.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3i14_e626_kind lin3e626_leaf lin3e615_edit lin3e20_zone lin3e42_fast lin3e521_scale lin3e595_calls lin3e550_first lin3e619_top lin3e617_lift lin3b2_rle lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size atDate clockAt lin3e525_bridge.freeAt lin3e529_join.newRows lin3e578_head.rootCall.
From L3 Require Import lin3e629_hit lin3i14_e629_hit lin3e629_resume lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3i14_e626_law.restoredAt digitAt stableSize.
Definition resumed n D C g j w s p h c :=
 let k:=level n in let q:=S (Pnx C) in let Q:=callDate (clockAt D (S j)-1) in
 exists rho z R v dst, let a:=nextKind s rho in let b:=nextSize s p q rho in
 digitAt k Q (dbHeight C h) z rho /\ rho<4 /\
 Q+5=4^(S (length D))*(j+4) /\
 suffix a b=den R 0inf /\ stableSize a b (growChild q) /\ payBand p q v /\
 c -[tm]->+ dst /\ lin3e617_lift.pending n (Fb1R (S n)) R D C g (S j) (paidRows v w) dst.
Local Transparent digitAt lin3i14_e626_law.restoredAt.
Theorem next_visit n D C g j w s p h c R x :
 let k:=level n in let q:=S (Pnx C) in
 7<=k -> firstPrice k x -> clockAt D (S j)<=x -> RegA C ->
 stableSize s p q -> suffix s p=den R 0inf ->
 waitingAt n (Fb1R (S n)) R D C g j (dbHeight C h) (dvHeight C h) w c -> w<>[] ->
 resumed n D C g j w s p h c.
Proof.
 intros k q K X L A Size E W N.
 pose proof (regular_limit k x (callDate (clockAt D (S j)-1)) K X ltac:(unfold callDate;lia)) as B.
 destruct (direct_request _ _ _ _ _ _ _ _ _ _ _ K B A Size E W N)
   as (rho & z & mid & H & Path & Stop & Rt & v & last & Tail & Pay & Run & Free & Root & Calls).
 destruct (resume_root n (Fb1R (S n)) Rt D C g j (paidRows v w) x (paidRows v z) last
   K X L Root Calls Free) as (dst & Move & Next).
 exists rho,z,Rt,v,dst. split;[exact H|]. split.
 - destruct H as (d & ds & row & ss & _ & _ & _ & ->).
   destruct (bres_spec (leafReading (d::ds) (row::ss) (atDate k (callDate (clockAt D (S j)-1))))) as (_ & _ & I).
   exact I.
 - split.
   + unfold afterDate in Stop. rewrite <-Stop. rewrite Nat.add_succ_r. reflexivity.
   + exact (conj Tail (conj (size_closed _ _ _ _ Size) (conj Pay
       (conj (progress_trans _ _ _ _ Path (progress_trans _ _ _ _ Run Move)) Next)))).
Qed.
