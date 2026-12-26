From L3 Require lin3e105_skel lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e570_block lin3e570_row lin3e570_slots lin3e714_reserve lin3e714_train lin3e715_saved lin3e722_price lin3e724_tok lin3e727_six lin3e729_caller lin3e729_slots lin3e734_scale lin3e735_full lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e42_fast lin3e105_skel lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e41_tow lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e724_tok lin3e729_caller lin3e734_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token rowPrice lin3e271_full.train_cost p4.
From L3 Require Import lin3e729_slots lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e653_start.horizonX.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
From L3 Require Import lin3e715_saved lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque vtrain lin3e566_law.thirdValue rowFund lin3e653_start.horizonY thirdLength.
From L3 Require Import lin3e735_full lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Transparent rowPrice.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rowPrice oldSlots.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt p4.
Lemma gap_reserve d r h :
 let P:=dP d in
 RegA P -> P mod 4=0 ->
 (forall i,h<i<h+4 -> earlyPrice P (rowPrice d r i)) ->
 taggedGap (Pnx P) (keptAt d r h).
Proof.
 intros P R D Pay.
 pose proof (returned_band P _ _ _ R D (Pay (S h) ltac:(lia))
   (Pay (S (S h)) ltac:(lia)) (Pay (h+3) ltac:(lia))) as [B M].
 unfold keptAt,feeAt,returnGap. fold P.
 pose proof (big_price (Pnx P) ltac:(unfold Pnx;pose proof (proj1 (proj1 R));lia)).
 split;[unfold ranged;lia|].
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
Local Transparent oldSlots.
Lemma bare_slots d r u T :
 let h:=localDate (thirdLength u) in
 9<=u -> u mod 4=1 -> (2<=dlam d)%Z ->
 oldSlots d r u T=trailRuns [keptAt d r h] T.
Proof.
 intros h L D Y.
 assert (N:u-thirdDate (thirdLength u)=0).
 { pose proof (third_tail u L). pose proof (Nat.div_mod u 4 ltac:(lia)).
   unfold thirdDate in *. lia. }
 unfold oldSlots,returnFields. rewrite N,<-kept_gap by exact Y. reflexivity.
Qed.
Lemma pay_marker b P q s g :
 fullRoom b P q -> taggedGap (Pnx P) g -> funding b false P q 3 s ->
 exists a,vmk s g=Some a /\ funding (b+1) false (Pnx P) (S q) 3 a.
Proof.
 intros (D & L & W & U) [A T] H.
 assert (J:upRoom b P (q-P-1)).
 { split;[exact D|]. split;[exact L|]. split;lia. }
 pose proof (lift_price _ _ _ J) as Cost. replace (q-P-1+P+1) with q in Cost by lia.
 pose proof (big_price P L) as F.
 assert (Y:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ Y).
 pose proof (lift_reserve b (p4 P) (p4 (Pnx P)) KE 1 q 3 s (proj1 D)
   ltac:(lia) ltac:(lia) Cost H) as Next.
 assert (V:64<=q<=limit (Pnx P)).
 { unfold limit,Pnx in *. rewrite Nat.pow_2_r in U|-*. nia. }
 destruct (scale_marker (b+1) (Pnx P) KE 1 q 3 s g ltac:(lia)
   Y V ltac:(discriminate) Next A) as (d & E & G).
 rewrite T in G. exact (ex_intro _ d (conj E G)).
Qed.
