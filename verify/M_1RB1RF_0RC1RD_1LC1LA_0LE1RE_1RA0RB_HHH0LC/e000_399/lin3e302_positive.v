From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo.
Import ListNotations.
From L3 Require Import lin3e302_slope lin3e302_pure.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma large_difference l A :
 2<=l -> 128<=A ->
 let m:=muL l in
 A*m^2<=A*(l*m^3)-(A+1+4*l)*m^2.
Proof.
 intros L B m.
 assert (Y:5<=m) by (unfold m,muL;lia).
 assert (T:A<=A*(l*m)-(A+1+4*l)).
 { assert (5*l<=l*m) by nia. nia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ (m^2) ltac:(nia) T).
 replace (A*(l*m^3)-(A+1+4*l)*m^2) with
    ((A*(l*m)-(A+1+4*l))*m^2) by ring. assumption.
Qed.
Lemma slope_pos l A F :
 2<=l -> 128<=A -> 1<=F -> 0<slope l A F.
Proof.
 intros L U V. pose proof (large_difference _ _ L U) as H.
 pose proof (lamNext_ge l L) as T.
 unfold slope. set (m:=muL l) in *. set (b:=l*m^3) in *.
 set (c:=(A+1+4*l)*m^2) in *. set (N:=lamNext l) in *.
 assert (M:5<=m) by (unfold m,muL;lia).
 assert (Hb:0<b) by (unfold b;apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 assert (Hc:0<c) by (unfold c;apply Z.mul_pos_pos;nia).
 assert (E:N<=(N-1)*2*F) by nia.
 assert (X:0<=A*m^2) by (apply Z.mul_nonneg_nonneg;nia).
 assert (Bound:N*(A*m^2)<=(N-1)*2*F*(A*b-c)).
 { apply Z.mul_le_mono_nonneg;lia. }
 nia.
Qed.
Lemma factor_pos P l : 2<=l -> 0<factor P l.
Proof.
 intro L. unfold factor,multiplier. apply Z.mul_pos_pos.
 - unfold spread,muL. apply Z.mul_pos_pos;nia.
 - apply slope_pos;[exact L| |].
   + pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia.
   + pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (2*P+5)) ltac:(lia) ltac:(lia)). lia.
Qed.
