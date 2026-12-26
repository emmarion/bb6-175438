From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e257_exit lin3e257_gate lin3e257_budget lin3e39_link lin3e257_forget.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma increasing_exit l k r n m :
 2<=l -> 0<=vL l k r -> (m=n \/ m=S n) ->
 exitR l k r n<=exitR l k (scG l k r) m.
Proof.
 intros L V E. unfold exitR. rewrite vL_scG.
 apply Z.div_le_mono;[lia|]. apply Z.sub_le_mono_r.
 assert (Y:1<=muL l) by (unfold muL;lia).
 assert (P:0<=muL l^Z.of_nat n) by (apply Z.pow_nonneg;lia).
 destruct E as [-> | ->].
 - apply Z.div_le_mono;[apply Z.pow_pos_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;nia.
 - rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia.
   replace (muL l*muL l^Z.of_nat n*(l*vL l k r)) with
      (l*(muL l*(muL l^Z.of_nat n*vL l k r))) by ring.
   rewrite Z.div_mul_cancel_l by (try lia;apply Z.pow_nonzero;lia).
   apply Z.div_le_mono;[apply Z.pow_pos_nonneg;lia|].
   assert (0<=muL l^Z.of_nat n*vL l k r) by nia. nia.
Qed.
Definition sizeTest d (z:input) := outR d (fst z) (markers (snd z)).
Definition nonneg d (z:input) := 0<=vL (dlam d) (dkap d) (fst z).
Lemma rising d z : 2<=dlam d -> nonneg d z ->
 nonneg d (moveR d z) /\ sizeTest d z<=sizeTest d (moveR d z).
Proof.
 intros L H. split.
 - unfold nonneg,moveR,scaleR in *. cbn [fst]. rewrite vL_scG. nia.
 - unfold sizeTest. cbn [moveR fst snd]. apply increasing_exit;[exact L|exact H|].
   destruct z as [r [[[n G] [g|]] [gf|]]];cbn [snd localNext markers];auto.
Qed.
Lemma peak d z i j :
 2<=dlam d -> nonneg d z -> (i<=j)%nat ->
 sizeTest d (atR d i z)<=sizeTest d (atR d j z).
Proof.
 intros L H B.
 assert (N:forall a,nonneg d (atR d a z)).
 { intro a. induction a;[exact H|exact (proj1 (rising d _ L IHa))]. }
 induction B;[lia|].
 exact (Z.le_trans _ _ _ IHB (proj2 (rising d _ L (N m)))).
Qed.
