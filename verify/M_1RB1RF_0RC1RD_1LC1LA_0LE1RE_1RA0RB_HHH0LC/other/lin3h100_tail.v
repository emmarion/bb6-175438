From L3 Require lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e123_chk lin3e20_zone lin3e35_hcr lin3e42_fast lin3e51_vbf lin3e51_wakef lin3e714_train lin3e715_saved lin3e722_gap lin3e723_intro lin3e723_word lin3e93_sweep lin3f23_bottom lin3h100_zone.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e20_zone lin3e35_hcr lin3e105_skel lin3e123_chk lin3e714_train lin3e715_saved lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e105_skel lin3e723_intro lin3e723_word lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3b1_jump lin3e42_fast lin3e51_vbf lin3e51_wakef lin3f23_bottom lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e722_gap lin3h100_zone lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
Lemma tagged_between P g : taggedGap P g -> between P P g.
Proof. intros (R & _). exact R. Qed.
Lemma word_between P g :
 let p:=2*P+3 in
 RegA P -> 128<=P -> priceB P g ->
 bchk p g=true /\ between P (Pnx P) (g-bneed p) /\ (residueB P g=3 -> rN (g-bneed p)=3).
Proof.
 intros p R L Pr.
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
 split;[|split].
 - unfold p in *. unfold bchk. rewrite (child_length _ (proj1 (proj2 R))).
   rewrite Nat.eqb_refl,(proj2 (Nat.leb_le 1 (2*P+3)) ltac:(lia)),(proj2 (N.leb_le _ _) Le). reflexivity.
 - unfold between. lia.
 - intro Rs. unfold residueB,frozenCost in Rs. fold p in Rs. unfold rN in *.
   assert (Eq:(g-bneedV p=(g-bneed p)+2*(lin3b1_jump.LpN p-lin3b1_jump.LpN (p-1))*4)%N) by lia.
   rewrite Eq,N.Div0.mod_add in Rs. exact Rs.
Qed.
