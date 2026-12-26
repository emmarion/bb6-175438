From L3 Require lin3e41_tow lin3e42_fast lin3e565_pass lin3e570_block lin3e570_row lin3e570_slots lin3e722_place lin3e722_price lin3e723_intro lin3e724_save lin3e724_tok lin3e725_tag.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e42_fast.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e723_intro lin3e722_place.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e41_tow lin3e565_pass lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e724_tok lin3e724_save lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e257_div.token rowPrice lin3e271_full.train_cost lin3e93_sweep.p4.
Definition paidWindow d r h :=
 forall i, h<i<h+7 -> earlyPrice (dP d) (rowPrice d r i).
Lemma from_previous d r h :
 let P:=dP d in
 RegA P -> P mod 4=0 -> paidWindow d r h ->
 priceA P (feeAt d r (h+4)) /\
 priceB P (savedAt d r (h+4) (keptAt d r h)) /\
 residueB P (savedAt d r (h+4) (keptAt d r h))=3.
Proof.
 intros P R D Pay. split.
 - exact (good_fee P _ _ R D (Pay (S (h+4)) ltac:(lia)) (Pay (S (S (h+4))) ltac:(lia))).
 - pose proof (returned_band P _ _ _ R D (Pay (S h) ltac:(lia))
      (Pay (S (S h)) ltac:(lia)) (Pay (h+3) ltac:(lia))) as B.
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2).
   rewrite <-Z2N.inj_sub by lia.
   exact (saved_price P _ _ _ R D (Pay (h+4) ltac:(lia)) (Pay (S (h+4)) ltac:(lia)) B).
Qed.
Lemma paid_window d r h :
 plainRow d r -> (4*dM d<=4^Z.of_nat (dP d))%Z ->
 (forall i,h<i<h+7 -> rowFund d r i) -> paidWindow d r h.
Proof.
 intros A M F i I.
 destruct (price_bounds _ _ _ (F i I)) as [L U].
 split;[exact L|]. split;[lia|].
 exact (plain_digit d r i (i/2) A ltac:(pose proof (Nat.Div0.mul_div_le i 2);lia)).
Qed.
