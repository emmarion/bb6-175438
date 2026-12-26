From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e20_zone lin3e35_hcr lin3e39_sz lin3e51_vbf lin3e51_sweepv lin3e107_sweep lin3e111_marg lin3e707_train lin3e707_cost lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e723_word lin3e723_train lin3e723_intro lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ vfrzX vmk vend.
From L3 Require Import lin3e734_hold lin3e93_sweep lin3e737_ramp lin3e737_train.
Local Open Scope nat_scope.
Lemma room_half P :
 128<=P -> (p4 (2*P+1)<=frzroom KV (2*P+3)<=64*p4 (halfP P))%Z.
Proof.
 intro H. unfold frzroom. cbn [isV]. replace (2*P+3-1) with (2*P+2) by lia.
 split.
 - rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (2*P+2)).
   assert (p4 (2*P+1)<=4^Z.of_nat (S (2*P+2)))%Z by (rewrite p4_eq;apply Z.pow_le_mono_r;lia).
   pose proof (big_price (2*P+1) ltac:(lia)). lia.
 - pose proof (proj2 (six_bound (2*P+2) (halfP P) ltac:(unfold halfP;lia))) as B.
   rewrite LpF_eq in B. exact B.
Qed.
Theorem staged_B r P q s g :
 (1<=r<=Z.of_nat P)%Z -> halfP P+P+4<=q -> ChSz P -> wideEnough P q -> priceB P g -> margin r (p4 (halfP P)) KV 1 q 1 s ->
 exists a,vobjX s (OB (2*P+3) g)=Some a /\ funding (r+1) true (Pnx P) (q+PEof P) (residueB P g) a.
Proof.
 intros Pos Q0 Word W Band H.
 assert (XY:pX s (2*P+3)=2*P+2 /\ bnX s (2*P+3)=frozenCost P).
 { destruct s as [[[j Hd] y] I]. destruct H as [(-> & _) _].
   cbn [pX bnX kOf isV]. split;[lia|reflexivity]. }
 destruct XY as [X Y].
 destruct (upper_cost _ _ W) as ([L U] & C).
 pose proof W as (M & Q & D).
 assert (A:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ A) as F.
 pose proof (room_half P M) as T.
 pose proof (big_price (halfP P) ltac:(unfold halfP;lia)) as F0.
 assert (U0:(p4 (2*P+1)<=p4 (halfP P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold halfP;lia).
 unfold priceB in Band.
 assert (Check:bchkV (2*P+3) g=true) by (apply size_check;[exact Word|unfold frozenCost in Band;lia]).
 destruct (variable_frozen r _ q (2*P+3) s g (proj1 Pos) F0 Q ltac:(lia) ltac:(lia) Check H) as (v & E & J).
 destruct (half_train r P q v (proj1 Pos) W J) as (u & R & G).
 pose proof (small_cost (2*P+1) (q+(2*P+2)) ltac:(lia) D) as B.
 pose proof (raise_bound r P (Pnx P) (q+(2*P+2)) Pos M ltac:(unfold Pnx;lia) ltac:(unfold Pnx,halfP in *;lia)) as Cost.
 pose proof (lift_reserve r (p4 (halfP P)) (p4 (Pnx P)) KE 0 (q+(2*P+2)) 2 u (proj1 Pos) ltac:(lia) ltac:(lia) Cost G) as Next.
 destruct (variable_false (r+1) _ (q+(2*P+2)) u (g-frozenCost P)%N ltac:(lia) F ltac:(lia) (Z.le_trans _ _ _ B U)
   ltac:(lia) Next) as (a & Z0 & K).
 exists a. split.
 - cbn [vobjX]. rewrite E,X,Y,R. exact Z0.
 - replace (q+PEof P) with (q+(2*P+2)+2) by (unfold PEof;lia). exact K.
Qed.
