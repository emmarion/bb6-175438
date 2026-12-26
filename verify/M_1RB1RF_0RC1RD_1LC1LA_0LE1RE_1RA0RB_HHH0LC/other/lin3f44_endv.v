From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e107_cfold lin3e126_foldz lin3e133_foldv lin3e133_vlife lin3e17_val lin3e626_kind lin3e93_sweep lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e17_val lin3e107_cfold lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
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
From L3 Require Import lin3e107_cfold lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e137_cnt.cntA.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA.
From L3 Require Import lin3e626_kind lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e626_kind lin3e126_foldz lin3e133_vlife lin3e133_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Definition wakesV s p Y g a :=
 forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep a W' G' /\
 cfgS s W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgS a W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS a W'+N.to_nat G'+length (fbVL p g)=n+clS s W+N.to_nat G+length (fzWL p Y (NV p+g)).
Lemma wakeV_join s p Y g a st :
 wakesV s p Y g a -> vobjZ a (ZV (dtsN p) (N.of_nat g))=Some st ->
 StepOKC s (fun r => fzW p Y ([S0]^^(NV p+g) *> r)) (length (fzWL p Y (NV p+g))) st.
Proof.
 intros Wk E W G Rp l n r.
 destruct (Wk W G Rp l n r) as (W1 & G1 & n1 & Rep1 & Run1 & Len1).
 destruct (vobjZC_ok _ _ _ E W1 G1 Rep1 l n1 r) as (W2 & G2 & n2 & Rep2 & Run2 & Len2).
 exists W2,G2,n2. split;[exact Rep2|]. split.
 - eapply evstep_trans;[exact Run1|].
   cbn [objZ] in Run2. rewrite Nat2N.id,dts_dtsN in Run2. exact Run2.
 - rewrite fbVL_len in Len1. cbn [olenZ1] in Len2. rewrite Nat2N.id in Len2. lia.
Qed.
Definition farOKd (kind:suffixKind) (kk:kd) :=
 match kind with
 | DeathTrain => kk<>KV
 | PlainB => kk=KE
 | FrozenV => kk=KE
 | _ => False
 end.
