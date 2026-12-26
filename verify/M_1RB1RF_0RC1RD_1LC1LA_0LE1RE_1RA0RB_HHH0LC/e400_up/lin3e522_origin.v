From L3 Require lin3e20_zone lin3e223_place lin3e238_formula lin3e238_poly lin3e238_range lin3e27_geo lin3e35_kap lin3e38_k2 lin3e39_inst lin3e39_link lin3e511_price lin3e511_rem lin3e511_scale lin3e514_deficit lin3e515_fund lin3e516_law lin3e516_origin lin3e516_value lin3e93_sweep lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e38_k2 lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque kap2K c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token.
From L3 Require Import lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K lin3e504_hist.due lin3e512_range.payout lin3e507_seq.fee.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt lin3e257_div.bill.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque upperP lin3e512_range.payout lin3e507_seq.fee lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e35_kap lin3e93_sweep.
Local Transparent upperP.
From L3 Require Import lin3e514_deficit lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt kap2K c2K upperP lin3e504_age.aged lin3e507_seq.fee lin3e257_div.token lin3e512_range.payout lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e511_price lin3e511_rem lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque kap2K c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3e512_range.payout lin3e507_seq.fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
From L3 Require Import lin3e515_fund lin3e39_link lin3e238_poly lin3e238_formula lin3e238_range lin3e39_inst lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque kap2K lin3e504_age.aged lin3e504_hist.due upperP.
From L3 Require Import lin3e516_origin lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e237_amount.budget3.
From L3 Require Import lin3e516_law lin3e516_value lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque remainder.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent upperP.
Local Opaque lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3.
Definition skew ka := -3*Z.of_nat (upstairs ka)-9.
Definition floorPart ka := 6400+p4 ka*32000.
Definition variation ka d := (87+30*p4 ka)*bump d.
Definition highAge ka d j := Nat.iter j (reG lam3 (kap3K ka)) (remainder ka d).
Lemma first_variation ka d h : (60<=ka)%nat -> (1<=d)%nat ->
 (spanT (S (S d))<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 exists z, 15*(skew ka-remainder ka d)=floorPart ka+variation ka d+z*mZ h.
Proof.
 intros K D H W. unfold skew. rewrite (full_amount ka d K D H),(triple_shift ka _ ltac:(lia)),cost_const by lia.
 set (P:=upperP ka). set (u:=anchor ka d). set (a:=4^Z.of_nat P).
 destruct (paid_low ka d (d-1) (S h) ltac:(lia) W) as [b B].
 destruct (fee_mod ka (S h) ltac:(lia) W) as [c C]. fold u in B.
 unfold comp in B. pose proof (adjust u (kap2K ka) (lift3 0) (fixedFee ka) (Z.of_nat P) (p4 ka) (weight d (d-1)) (p4 (S h)) b c B C eq_refl (upper_level ka ltac:(lia))) as E.
 fold P in E. fold boost in E. fold (bump d) in E. fold (smallPart d) (highPart d) in E.
 destruct (lift_zero a) as [z Z0].
 assert (T:(S h<=P)%nat) by (unfold P,upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold a in Q. fold (mZ h) in Q.
 rewrite (p4_eq (S h)) in E.
 change (Z.of_nat (upstairs ka)) with (Z.of_nat (4*P+8)).
 replace (Z.of_nat (4*P+8)) with (4*Z.of_nat P+8) by lia.
 rewrite Z0. exists (-(10*b+lift3 0*((lam2-1)*b+c))+15*q*(64-z*vL lam2 (kap2K ka) u)).
 rewrite Q. fold (mZ h) in E.
 unfold smallPart,highPart in E. unfold floorPart,variation.
 ring_simplify. ring_simplify in E. lia.
Qed.
Lemma velocity ka d h : (60<=ka)%nat -> (1<=d)%nat ->
 (spanT (S (S d))<=ka)%nat -> (2*S h<=P0K ka)%nat ->
 exists z, 15*vL lam3 (kap3K ka) (remainder ka d)=
  -(lam3-1)*variation ka d+z*mZ h.
Proof.
 intros K D H W. rewrite (full_amount ka d K D H),triple_factor by lia.
 set (a:=4^Z.of_nat (upperP ka)). set (u:=anchor ka d).
 destruct (paid_low ka d (d-1) (S h) ltac:(lia) W) as [b B].
 destruct (fee_mod ka (S h) ltac:(lia) W) as [c C]. fold u in B.
 fold (anchor ka d) in B. fold u in B. rewrite (p4_eq (S h)) in B,C. fold (mZ h) in B,C.
 assert (T:(S h<=upperP ka)%nat) by (unfold upperP,Pnx,PK;lia).
 destruct (pow4_div _ _ T) as [q Q]. fold a in Q. fold (mZ h) in Q.
 destruct (lift_zero a) as [z Z0].
 assert (R:15*vL lam2 (kap2K ka) u=
   -(lam2-1)*comp ka d (d-1)+mZ h*((lam2-1)*b+c)).
 { unfold vL. replace (15*((lam2-1)*u+kap2K ka)) with
     ((lam2-1)*(15*u)+15*kap2K ka) by ring. rewrite B,C. ring. }
 replace (lam3-1) with (weight3*(lam2-1)) by reflexivity.
 exists (weight3*(boost*((lam2-1)*b+c)+15*(lam2-1)*q*z*vL lam2 (kap2K ka) u)).
 rewrite Z0,Q. fold boost.
 replace (variation ka d) with (boost*comp ka d (d-1)) by (unfold variation,bump,comp;ring).
 unfold boost. generalize R. generalize (vL lam2 (kap2K ka) u). generalize (comp ka d (d-1)),(mZ h),(lift3 0),lam2,weight3.
 intros X M L l w V E.
 replace (15*(w*(10+(l-1)*(L+q*M*z))*V)) with
   (w*(10+(l-1)*L)*(15*V)+15*w*(l-1)*q*M*z*V) by ring.
 rewrite E. ring.
Qed.
