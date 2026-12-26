From L3 Require lin3e227_upper lin3e318_three lin3e39_inst lin3e41_tow lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e664_prefix lin3e665_align lin3e675_zero lin3e695_turn lin3e716_iter.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e318_three lin3e573_order lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_head lin3e675_zero lin3e695_turn lin3e665_align.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e663_rate lin3e716_iter.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL lin3e9_unit.KR valueAt lin3e594_prefix.passGaps lin3e570_row.rowIn lin3e9_unit.AP.
Lemma fifty i : (50<=lamT i)%Z.
Proof.
 transitivity (4^3)%Z;[lia|].
 refine (Z.le_trans _ _ _ _ (retreat_bound i)). apply Z.pow_le_mono_r;[lia|].
 destruct i;unfold retreat;[lia|]. pose proof (Nat.pow_nonzero 4 i ltac:(lia)). lia.
Qed.
Lemma next_full d r i u :
 viable d r -> dlam d=lamT i -> rapid d ->
 (dM d<valueAt d r u (u/2))%Z ->
 fitsRow d r (S u) (u/2) /\ forced d r (S u) /\ wideMarker d r (S u)<=u/2.
Proof.
 intros V L A Excess. pose proof (fifty i) as G.
 destruct A as (_ & K & M & _ & B & Cost).
 assert (T:(tollL (dP d)<=valueAt d r (S u) (u/2))%Z).
 { rewrite aged_mark by (exact (proj1 V) || (pose proof (Nat.Div0.mul_div_le u 2);lia)). nia. }
 destruct (reached_bar d r (S u) (u/2) (Nat.Div0.div_le_mono u (S u) 2 ltac:(lia)) ltac:(lia))
   as [F H]. split;[|exact (conj F H)].
 destruct (Nat.eq_dec (wideMarker d r (S u)) (u/2)) as [E|N].
 - right. split;[exact H|]. unfold pays. rewrite E. exact T.
 - left. lia.
Qed.
Lemma restart_visits d r i u :
 viable d r -> dlam d=lamT i -> rapid d -> durable d r u -> markedFrom d r u ->
 (dM d<valueAt d r u (u/2))%Z ->
 forall t,canKeep d r (S u+t) (savedCount d r (S u) (u/2) t).
Proof.
 intros V L A Long Mark X t.
 destruct (next_full d r i u V L A X) as (Fit & F & Small).
 assert (Y:forall a,forced d r (S u+a) /\ wideMarker d r (S u+a)<=u/2).
 { intro a. destruct (drift _ _ _ _ a (proj1 V) (proj1 (proj2 (proj2 V))) L F) as [B C].
   split;[exact B|lia]. }
 destruct (Y t) as [G H].
 assert (N:savedCount d r (S u) (u/2) t<=S u+t /\ fitsRow d r (S u+t) (savedCount d r (S u) (u/2) t)).
 { destruct t as [|t];cbn [savedCount].
   - rewrite Nat.add_0_r. split;[pose proof (Nat.Div0.mul_div_le u 2);lia|exact Fit].
   - rewrite Nat.add_succ_r. split;[|exact (next_fits _ _ _ _ V L A (proj1 (Y t)))].
     pose proof (proj2 (Y t)). pose proof (Nat.Div0.mul_div_le u 2). lia. }
 split;[exact (proj1 N)|]. split;[exact (proj2 N)|]. split;[exact G|].
 split;[exact (Mark (S u+t) _ ltac:(lia) H)|].
 intros j J. exact (Long (S u+t) j ltac:(lia) ltac:(lia) (proj2 (proj2 (lin3e664_prefix.usable d r (S u+t) V)) _ J)).
Qed.
