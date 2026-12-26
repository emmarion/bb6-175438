From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any lin3e15_psi lin3s7_blk lin3r19_jump lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e213_train lin3e20_zone lin3e213_pair lin3e203_parent lin3e216_five lin3e218_return lin3e220_boundary lin3e221_loop lin3e223_place lin3e224_cross lin3e196_short lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma gap_for_stop n y :
 (p4 (depth n)<=3*Z.of_nat y)%Z -> 12*qHigh (level n)+4<=y.
Proof.
 intro Y. assert (A:qHigh (level n)<=4*depth n).
 { unfold qHigh,upperP,Pnx,depth,height,level,sizeM,PEof. lia. }
 assert (B:10<=depth n) by (unfold depth,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin (depth n-1) ltac:(lia)) as Z0. rewrite <-p4_eq in Z0.
 replace (depth n) with (S (depth n-1)) in Y by lia. rewrite fourS in Y. lia.
Qed.
Theorem stop_packet q rho m g d B :
 (1<=q)%nat -> 12*q<=g -> (12*Z.of_nat q<=value q d)%Z ->
 (rho<=maxSN (evenF q))%N -> debt q rho g=d ->
 mass (evenF q) rho m g=B ->
 exists X t h, lin3e196_short.stopped q (value q d) B X t h /\
 forall l r, scene (evenF q) rho l m g r -[tm]->* packet KE [] X l t h r.
Proof.
 intros Q G U J D M.
 assert (A:(rho<LpN q)%N) by (change (rho<=LpN q-1)%N in J;pose proof (LpN_pos q);lia).
 set (W:=blkN q rho).
 assert (L:length W=q) by apply blkN_length.
 assert (I:idx W=rho) by (unfold idx,W;rewrite valW_blkN by exact A;lia).
 assert (Pos:(1<=rho)%N).
 { destruct (N.eq_dec rho 0) as [Eq|Ne];[|lia]. clear - Eq J U D Q. rewrite Eq in J,D.
   pose proof (used_psi (evenF q) 0 0 (or_introl eq_refl) J (N.le_refl _)) as Z0.
   rewrite N.sub_diag in Z0. pose proof (base_range q). unfold value in U. unfold debt in D. lia. }
 destruct (identify [] q tE W eq_refl (blk_okG _ _ A) L ltac:(lia)
   (or_introl eq_refl)) as (_ & _ & C & P).
 change (phiFN (evenF q) (idx W)=((2::[])++dg W++[0],tE)) in C.
 change (psi (evenF q) (idx W)=(Ew W+bias [] q tE)%Z) in P.
 rewrite I in C,P.
 pose proof (used_psi (evenF q) rho rho (or_introl eq_refl) J (N.le_refl _)) as R.
 rewrite N.sub_diag in R.
 assert (E:(Ew W-Z.of_nat g=value q d)%Z) by (unfold debt in D;unfold value,base;lia).
 assert (H:data KE [] q (value q d) B W m g).
 { split;[intro Z0;rewrite Z0 in L;cbn in L;lia|]. split;[reflexivity|].
   split;[exact L|]. split;[unfold room;rewrite L;lia|]. split;[exact E|].
   unfold mass,cellsFN in M. rewrite C in M. exact M. }
 destruct (stop_at _ _ _ _ _ _ H ltac:(lia)) as (X & t & h & S1 & Run).
 exists X,t,h. split;[exact S1|]. intros l r. unfold scene. rewrite C. exact (Run l r).
Qed.
