(* lin3xs6_z_i42_link: lin3i42_link WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i42_link. *)
From L3 Require lin3e105_skel lin3e20_zone lin3e257_budget lin3e39_sz lin3e41_tow lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e722_place lin3e723_intro lin3e725_tag lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3h97_row lin3h97_scan.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e105_skel lin3e525_tick lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e725_tag lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e39_sz lin3e257_budget lin3e105_skel lin3f10_guard lin3xs6_z_f10_guard lin3e722_place lin3e723_intro lin3e707_cost lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e715_saved.
From L3 Require Import lin3i42_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Definition stateG mg P (f:gfront) q s := margin mg (p4 P) (fK (fst f)) (sH (fst f)) q (snd f) s.
Lemma gaps_G mg P f gs q s :
 rOK mg -> 128<=P -> Forall (taggedGap P) gs -> 64<=q -> q+length gs<=limit P ->
 gapsOKG f (length gs) -> stateG mg P f q s ->
 exists e,vtrain s gs=Some e /\ stateG mg P (gapsG f (length gs)) (q+length gs-gapAdjG f (length gs)) e.
Proof.
 intros R0 L T Q Lim Ok H.
 assert (R1:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct f as [fr b]. unfold stateG in *. cbn [fst snd] in *.
 destruct gs as [|g gs].
 - exists s. cbn [length gapsG gapAdjG]. replace (q+0-0) with q by lia. split;[reflexivity|exact H].
 - inversion T as [|? ? [X Gr] T1];subst. cbn [length] in *.
   pose proof (big_price P L) as Y. pose proof (small_cost P q L ltac:(unfold limit in Lim;lia)) as D.
   assert (Any:forall k h,k<>KV -> margin mg (p4 P) k h q b s ->
     exists e,vtrain s (g::gs)=Some e /\ margin mg (p4 P) k h (q+S (length gs)) 3 e).
   { intros k h J M.
     destruct (scale_marker mg P k h q b s g R1 L ltac:(lia) J M X) as (a & E & A). rewrite Gr in A.
     destruct (tagged_train mg P k h gs R1 L J T1 (S q) a ltac:(lia) ltac:(lia) A) as (e & V & W).
     exists e. cbn [vtrain]. rewrite E. split;[exact V|].
     replace (q+S (length gs)) with (S q+length gs) by lia. exact W. }
   destruct fr;cbn [gapsG gapAdjG gapsOKG fst snd fK sH] in *.
   + destruct (Any KE 1 ltac:(discriminate) H) as (e & V & W). exists e. rewrite Nat.sub_0_r. exact (conj V W).
   + destruct (Any K1 0 ltac:(discriminate) H) as (e & V & W). exists e. rewrite Nat.sub_0_r. exact (conj V W).
   + destruct Ok as [->| ->];cbn [Nat.eqb].
     * destruct (rejoin_h mg P 1 q s g R1 L ltac:(lia) H (conj X Gr)) as (v & X0 & V0).
       destruct (tagged_train mg P KE 1 gs R1 L ltac:(discriminate) T1 q v Q ltac:(lia) V0) as (e & V & W).
       exists e. cbn [vtrain]. rewrite X0. split;[exact V|].
       replace (q+S (length gs)-1) with (q+length gs) by lia. exact W.
     * destruct X as [Ga Gb].
       destruct (unwrap_r mg (p4 P) 1 q s g R0 Y Q H ltac:(lia) Gb) as (a & E & M).
       change (flipH 1) with 0 in M. change (if Nat.eqb 1 1 then q else q-1) with q in M. rewrite Gr in M.
       change (4+3 mod 2) with 5 in M.
       destruct gs as [|g2 gs].
       -- exists a. cbn [vtrain length]. rewrite E. split;[reflexivity|].
          replace (q+1-1) with q by lia. exact M.
       -- inversion T1 as [|? ? [X2 Gr2] T2];subst. cbn [length] in *.
          destruct (scale_marker mg P K1 0 q _ a g2 R1 L ltac:(lia) ltac:(discriminate) M X2) as (b2 & E2 & M2).
          rewrite Gr2 in M2.
          destruct (tagged_train mg P K1 0 gs R1 L ltac:(discriminate) T2 (S q) b2 ltac:(lia) ltac:(lia) M2) as (e & V & W).
          exists e. cbn [vtrain]. rewrite E,E2. split;[exact V|].
          replace (q+S (S (length gs))-1) with (S q+length gs) by lia. exact W.
Qed.
Definition rowGuardG mg d r u m (v:lin3e257_budget.fields) (f:gfront) lo hi :=
 let P:=dP d in let t:=m-u in let h:=u/2 in let c:=savedCount d r u h t in
 rOK mg /\ rOK (mg+1) /\ 128<=P /\ (0<t -> lin3h97_row.rowOK d r u) /\
 guardsW d r u h t /\ pricesFit d r m c /\
 gapsOKG f c /\ (0<t -> snd (gapsG f c)=3 /\ fst (gapsG f c)<>FV) /\
 botOKG P (midG f c t) v /\
 Z.to_nat (mg-536870912)+(Pnx P+39)<=lo /\ hi+rowGrow d r u m+3<=limit P.
