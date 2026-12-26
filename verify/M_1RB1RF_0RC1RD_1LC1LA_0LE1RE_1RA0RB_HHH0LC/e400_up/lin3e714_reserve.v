From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel lin3e111_marg lin3e123_tg.
Import ListNotations.
From L3 Require Import lin3e707_guard lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition keep k X := if isV k then 256*X else 32*X.
Definition margin r X k h q b s :=
 fits s (k,h,q,b) /\ exists m, Mg s m /\ zl s<=r*(m-keep k X).
Theorem margin_start X k h q b s :
 safeFold X k h q b s -> margin 8 X k h q b s.
Proof.
 intros (F & m & H & A). split;[exact F|]. exists m. split;[exact H|].
 unfold cushion,keep in *. destruct (isV k);lia.
Qed.
Lemma bounds r X k h q b s :
 1<=r -> 64<=X -> BQ q<=X -> margin r X k h q b s ->
 exists m,Mg s m /\ BQ q<=m /\ zl s<=r*(m-keep k X).
Proof.
 intros R A Q (F & m & M & B). exists m. split;[exact M|]. split;[|exact B].
 rewrite (zl_fits _ _ F) in B.
 pose proof (zlK_ge (k,h,q,b)) as D. cbn [qK] in D. assert (0<p4 q) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (0<=m-keep k X) by nia. unfold keep in *. destruct (isV k);lia.
Qed.
Lemma lift_reserve r X Y k h q b s :
 1<=r -> 0<=X -> 0<=Y ->
 r*(r+1)*(256*Y)<=2*p4 q ->
 margin r X k h q b s -> margin (r+1) Y k h q b s.
Proof.
 intros R A B D (F & m & M & H). split;[exact F|]. exists m. split;[exact M|].
 pose proof (zlK_ge (k,h,q,b)) as L. cbn [qK] in L. rewrite <-(zl_fits _ _ F) in L.
 assert (U:0<=keep k X) by (unfold keep;destruct (isV k);lia).
 assert (V:keep k Y<=256*Y) by (unfold keep;destruct (isV k);lia).
 assert (m-keep k X>=(r+1)*(256*Y)) by nia.
 assert ((r+1)*(m-keep k Y)>=r*(m-keep k X)) by nia. lia.
Qed.
Lemma marker_margin r X z t m g :
 1<=r -> 64<=X -> g<=64*X -> 2*t=8*z ->
 z<=r*(m-32*X) -> t<=r*(4*m-g-28-32*X).
Proof.
 intros R A G E B. replace t with (4*z) by lia.
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ 4 ltac:(lia) B) _).
 rewrite Z.mul_assoc, (Z.mul_comm _ r), <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma end_margin r X z t m g c u :
 1<=r -> 64<=X -> g<=64*X -> u<=256*X -> 32<=c ->
 2*t=2*c*z -> z<=r*(m-32*X) -> t<=r*(c*m-g-256-u).
Proof.
 intros R A G U C E B. replace t with (c*z) by nia.
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ c ltac:(lia) B) _).
 rewrite Z.mul_assoc, (Z.mul_comm _ r), <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;nia.
Qed.
