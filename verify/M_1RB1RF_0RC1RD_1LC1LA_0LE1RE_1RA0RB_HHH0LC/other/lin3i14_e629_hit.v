From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_asc lin3e20_zone lin3e221_loop lin3e42_fast lin3e521_scale lin3e540_touch lin3e546_gate lin3e549_bounds lin3e582_step lin3e615_cross lin3e617_path lin3e619_top lin3e620_light lin3e623_stop lin3e626_leaf lin3e628_ratio lin3e629_hit lin3e91_chain lin3e93_sweep lin3i14_e626_kind lin3i14_e626_law lin3i14_e628_law lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3i14_e626_law lin3e221_loop lin3e540_touch lin3e546_gate lin3e549_bounds lin3e617_path lin3e91_chain lin3e628_ratio.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3i14_e626_kind lin3e626_leaf lin3e620_light lin3e623_stop lin3e615_cross lin3e582_step lin3e20_zone lin3e42_fast lin3e521_scale lin3e619_top lin3i14_e628_law lin3b2_rle lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size atDate clockAt lin3e525_bridge.freeAt lin3e529_join.newRows lin3e578_head.rootCall.
From L3 Require Import lin3e629_hit.
Theorem direct_request n D C g j w s p h c R :
 let k:=level n in let q:=S (Pnx C) in let Q:=callDate (clockAt D (S j)-1) in
 7<=k -> rootLimit k Q -> RegA C ->
 stableSize s p q -> suffix s p=den R 0inf ->
 waitingAt n (Fb1R (S n)) R D C g j (dbHeight C h) (dvHeight C h) w c -> w<>[] ->
 exists rho z dst,digitAt k Q (dbHeight C h) z rho /\
 c -[tm]->+ dst /\ restoredAt n D C g j w s p q rho z dst.
Proof.
 intros k q Q K B A Size E (v & z & Free & Call & T & J) N.
 destruct (open_plan _ _ _ _ _ _ T) as (d & ds & row & ss & L & Short & _ & Eq & F & U).
 pose proof (same_child _ _ _ F) as Z0.
 pose proof (short_light _ _ _ _ _ _ A Z0 Short) as Light.
 rewrite Eq in Free. pose proof Short as S0. rewrite relay_date in S0.
 destruct (path_stop _ _ _ _ _ _ _ _ _ L S0 Free) as (mid & Run & u & x & Carry & End).
 rewrite <-relay_date in End.
 rewrite U in T,J.
 set (r:=atDate k Q) in *.
 set (rho:=bres (leafReading (d::ds) (row::ss) r)).
 exists rho,z,mid. split.
 - exists d,ds,row,ss. exact (conj L (conj Short (conj U eq_refl))).
 - split;[exact Run|]. rewrite U. unfold rho,q. unfold q in Size. rewrite <-Z0 in Size |- *.
   destruct s.
   1:{ unfold stableSize in Size. exact (False_rect _ (proj1 Size)). }
   all: refine (wide_contact_law n D C g j w _ p (dbHeight C h) 0 d ds row ss u x mid v
      (dvHeight C h) K B Call T J N Short Light Carry _);
     exact (conj Size (ex_intro _ R (conj E End))).
Qed.
