From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3d28_dd lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e772_res lin3e767_cross lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e35_kap lin3e40_w4 lin3e38_lvl lin3e775_drop lin3e525_tick lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_room lin3e775_finish.
Local Open Scope Z_scope.
Definition shorter P a b G n T v :=
 let q:=(P+(P-n))%nat in
 exists i m,bill q n T true (T+scale (S q)) i m /\
 forall g l rr,(4100<=g)%N ->
 pos P a b G P l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+
 post q n v i m g l rr.
Theorem price_child k x a b :
 let P:=PL k 3 in let h:=(k+9)%nat in let G:=(sixGap P-8)%N in
 (3<=k)%nat -> x mod mZ h=c4h k -> overPrice P x -> firstBand P x ->
 contactData P x G a b ->
 let '(n,T,v):=priceSeek P x in
 stopped P h (lowStart P x) n T v /\ shorter P a b G n T v.
Proof.
 intros P h G K R High Band C.
 pose proof (price_drop k x a b K R High C) as Z. cbv zeta in Z. fold P h G in Z.
 destruct (priceSeek P x) as [[n T] v] eqn:W.
 destruct Z as [Stop Run]. split;[exact Stop|].
 set (q:=(P+(P-n))%nat) in *.
 destruct (child_room k x n T v K R Band Stop) as [Good Cl]. fold P h q in Good,Cl.
 pose proof (P4_ka k K) as Large. fold P in Large.
 assert (H:(2<=h<n)%nat) by (pose proof (proj1 Stop);unfold h in *;lia).
 destruct Stop as (L & _ & _ & _ & _ & _ & D & A). fold q in D,A.
 destruct (child_top q ltac:(unfold q;lia)) as (Ok & Len & _ & Id & _).
 pose proof (third_digit k x K R) as (d & z & _ & _ & _ & M). fold P h in M.
 assert (Size:(4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N).
 { apply N2Z.inj_le. rewrite p4_NZ. unfold marginSize,scale in M. lia. }
 set (g0:=Z.to_N (reserve q T)) in *.
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord q))+Z.of_N g0+Z.of_nat (hdd true)=
   -T-2*Z.of_nat q-6).
 { change (cellsW (childWord q)) with (kapG 3 q). unfold g0. rewrite Z2N.id by lia.
   unfold reserve. change (hdd true) with O. lia. }
 pose proof (scale_pos n) as N0.
 destruct (finish_child P h q n T true _ (childWord q) g0 2 v H Size ltac:(unfold q;lia)
    ltac:(unfold q;lia) Ok Len Id ltac:(unfold g0;lia) A ltac:(lia) Cl B)
    as (i & m & Cost & Path).
 exists i,m. split;[exact Cost|]. intros g l rr U.
 eapply evstep_progress_trans;[exact (Run l (Dd *> [S0]^^(N.to_nat g) *> rr))|].
 unfold freshAt. replace (Z.to_nat (reserve q T)) with (N.to_nat g0) by (unfold g0;lia).
 exact (Path g l rr U).
Qed.
