From L3 Require lin3e508_dist lin3e510_size lin3e511_scale lin3e514_deficit lin3e516_credit lin3e522_turn lin3e522_width lin3e93_sweep.
From Coq Require Import Arith Lia NArith ZArith.
From L3 Require Import lin3e508_dist lin3e510_size lin3e511_scale lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
From L3 Require Import lin3e522_turn lin3e522_width lin3e516_credit lin3e514_deficit lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque stretched.
Definition arc d j := ageWidth (d+2) j.
Definition crossAge d j := stretched d j+4*stretched (d+2) j.
Definition baseLo d j := 32285+87*crossAge d j.
Definition baseHi d j := 160000+30*crossAge d j.
Definition extent ka := (2*S (upstairs ka)+2)%nat.
Lemma pair_shape d j : (15|crossAge d j) /\ (p4 (spanT d)|crossAge d j).
Proof.
 destruct (stretched_shape d j) as [[a A] [b B]].
 destruct (stretched_shape (d+2) j) as [[c C] [f F]].
 unfold crossAge. split.
 - exists (a+4*c). rewrite A,C. ring.
 - exists (b+4*f*p4 16). rewrite B,F.
   replace (spanT (d+2)) with (spanT d+16)%nat by (unfold spanT;lia).
   rewrite quad_plus. ring.
Qed.
Lemma parts d j :
 32285<=baseLo d j /\ 32*baseLo d j<=p4 (arc d j) /\
 160000<=baseHi d j /\ 32*baseHi d j<=p4 (arc d j).
Proof.
 destruct (stretched_bound d j) as [B U].
 destruct (stretched_bound (d+2) j) as [C V].
 assert (T:p4 (ageWidth d j)<=p4 (arc d j))
   by (apply quad_le;unfold arc,ageWidth,reach_width,widthR,spanT;lia).
 assert (G:16777216<=p4 (arc d j)).
 { apply (quad_le 12 (arc d j) ltac:(unfold arc,ageWidth,reach_width,widthR;lia)). }
 fold (arc d j) in V. unfold baseLo,baseHi,crossAge. lia.
Qed.
