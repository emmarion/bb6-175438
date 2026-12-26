From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e229_last.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma shift_capacity l k h tl C j :
 2<=l -> GeoL l k (h::tl) ->
 capL l C (vL l k h) (j+length tl) ->
 capL l C (vL l k (last (h::tl) 0)) j.
Proof.
 intros L T H. unfold capL in *.
 rewrite Nat2Z.inj_add,!Z.pow_add_r in H by lia.
 pose proof (geo_last _ _ _ _ T) as E.
 rewrite <-Z.mul_assoc,<-E in H.
 apply (Z.mul_le_mono_pos_l _ _ (l^Z.of_nat (length tl)) ltac:(apply Z.pow_pos_nonneg;lia)).
 rewrite Z.mul_comm with (n:=l^Z.of_nat j) in H. rewrite Z.mul_assoc in H. rewrite (Z.mul_comm (muL l^Z.of_nat j)) in H.
 rewrite !Z.mul_assoc. exact H.
Qed.
Lemma cap_three l C V j :
 3<=l -> 0<=V -> capL l C V j -> 3^Z.of_nat j*V<=C.
Proof.
 intros L A H. unfold capL in H.
 apply (Z.mul_le_mono_pos_l _ _ (l^Z.of_nat j) ltac:(apply Z.pow_pos_nonneg;lia)).
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia. eapply Z.le_trans;[|exact H].
 apply Z.mul_le_mono_nonneg_r;[exact A|]. apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma room_tiny l a u k M :
 l=lam2 -> 0<=u -> 1<=k -> M<=a ->
 3^240*vL l k u<=vL l k M ->
 2^300*vL l k u<=a.
Proof. intros ->. unfold vL,lam2. lia. Qed.
