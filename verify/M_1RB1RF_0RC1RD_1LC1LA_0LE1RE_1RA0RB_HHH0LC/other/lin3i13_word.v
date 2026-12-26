From L3 Require lin3e0_fastphi lin3e123_chk lin3e35_hcr lin3e42_fast lin3e51_wakef lin3e714_train lin3e722_gap lin3e723_intro lin3e93_sweep lin3f23_bottom.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e35_hcr lin3e123_chk lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e35_hcr lin3e42_fast lin3e123_chk lin3e51_wakef lin3e722_gap lin3e723_intro lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3f23_bottom.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Lemma word_low P g :
 let p:=2*P+3 in
 RegA P -> 128<=P -> priceB P g -> residueB P g=3 ->
 (p4 P<=Z.of_N (g-bneed p))%Z.
Proof.
 intros p R L Pr Rs.
 destruct (square_scale P) as (S1 & S4 & S3).
 pose proof (paid_space P L) as Sp. pose proof (big_price P L) as Bp.
 pose proof (pow4_L p) as E1. rewrite <-p4_eq in E1.
 replace (S p) with (2*P+4) in E1 by (unfold p;lia). rewrite S4 in E1.
 pose proof (pow4_L (p-1)) as E2. rewrite <-p4_eq in E2.
 replace (S (p-1)) with (2*P+3) in E2 by (unfold p;lia). rewrite S3 in E2.
 pose proof (bneed_Z p) as N1. pose proof (bneedV_Z p ltac:(unfold p;lia)) as N2.
 rewrite LpF_eq in N1,N2.
 unfold priceB,frozenCost in Pr. fold p in Pr.
 set (T:=(p4 P*p4 P)%Z) in *. assert (T0:(4096<=T)%Z) by (unfold T;nia).
 assert (T1:(p4 P<=T)%Z) by (unfold T;nia).
 assert (Le:(bneed p<=g)%N) by lia.
 lia.
Qed.
