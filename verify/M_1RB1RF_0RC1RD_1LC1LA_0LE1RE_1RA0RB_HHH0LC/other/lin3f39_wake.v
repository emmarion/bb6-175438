From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e0_fastphi lin3e105_skel lin3e107_cfold lin3e107_sweep lin3e111_int lin3e17_val lin3e51_sweepv lin3e51_wakef lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e740_end lin3e741_train lin3e93_frz lin3e93_sweep lin3e98_frz0 lin3f10_guard lin3f14_frozen lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e0_fastphi lin3e17_val lin3e51_sweepv lin3e105_skel lin3e107_cfold lin3e107_sweep lin3e111_int lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e51_wakef lin3e107_cfold lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e714_step lin3e714_train lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
From L3 Require Import lin3e105_skel lin3f14_frozen lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e17_val.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e0_fastphi lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e107_cfold lin3e707_train lin3f10_guard lin3e714_reserve lin3e707_cost lin3e51_wakef lin3f14_frozen lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e653_start.horizonX.
From L3 Require Import lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e51_wakef lin3e707_cost lin3e714_train lin3e714_step.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ vfrzX vmk vend.
From L3 Require Import lin3e741_train lin3e93_frz lin3e98_frz0 lin3e740_end lin3e707_train lin3e707_cost lin3e111_int lin3e714_step lin3e714_train lin3f10_guard lin3f14_frozen lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Definition wakes s p g a :=
 forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep a W' G' /\
 cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS a W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS a W'+N.to_nat G'+length (fbL p g)=n+clS s W+N.to_nat G+length (fzBL p (Nfz p+g)).
Lemma wake_join s p g a st :
 wakes s p g a -> vobjX a (OT (dtsN p) (N.of_nat g))=Some st ->
 StepOKC s (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (length (fzBL p (Nfz p+g))) st.
Proof.
 intros Wk E W G Rp l n r.
 destruct (Wk W G Rp l n r) as (W1 & G1 & n1 & Rep1 & Run1 & Len1).
 destruct (vobjXC_ok _ _ _ E W1 G1 Rep1 l n1 r) as (W2 & G2 & n2 & Rep2 & Run2 & Len2).
 exists W2,G2,n2. split;[exact Rep2|]. split.
 - eapply evstep_trans;[exact Run1|].
   cbn [objsV] in Run2. rewrite dts_dtsN,Nat2N.id in Run2. exact Run2.
 - rewrite fbL_len in Len1. cbn [olen1] in Len2. rewrite Nat2N.id in Len2. lia.
Qed.
Lemma train_after r P h1 q1 p a :
 rOK r -> 128<=P -> p<=P -> 64<=q1 -> q1+p+3<=limit P ->
 margin r (p4 P) KE h1 q1 4 a ->
 exists d,vobjX a (lastTrain P p)=Some d /\
 margin r (p4 P) K1 h1 (q1+p+3) (rN (N.of_nat (finishPay P))) d.
Proof.
 intros R0 L LP Q Y F. pose proof R0 as [R1 _].
 pose proof (big_price P L) as B.
 destruct (bank_marker r (p4 P) KE h1 q1 4 a (6*LpF p) R1
   (small_cost P q1 L ltac:(unfold limit in Y;lia)) B Q ltac:(discriminate)
   F (N2Z.is_nonneg _) (proj2 (six_bound p P LP))) as (d0 & E & H).
 rewrite six_res in H.
 destruct (scale_six r P KE h1 p R1 L ltac:(discriminate) LP (S q1) d0 ltac:(lia) ltac:(lia) H)
   as (u & Train & Next).
 pose proof (small_cost P (S q1+p) L ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (end_false r (p4 P) h1 (S q1+p) u (N.of_nat (finishPay P)) R0 B ltac:(lia) ltac:(lia) Next)
    as (d & O & Good).
 exists d. split.
 - cbn [lastTrain vobjX vobj dtsN vtrain]. rewrite E,Train. exact O.
 - replace (q1+p+3) with (S q1+p+2) by lia. exact Good.
Qed.
