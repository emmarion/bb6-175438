From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e302_positive.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma broad_slope l A F :
 2<=l -> 128<=A -> 1<=F ->
 slope l A F <= 4*F*lamNext l*(A*(l*muL l^3)).
Proof.
 intros L U V. pose proof (large_difference _ _ L U) as H.
 pose proof (lamNext_ge l L) as T.
 unfold slope. set (m:=muL l) in *. set (b:=l*m^3) in *.
 set (c:=(A+1+4*l)*m^2) in *. set (N:=lamNext l) in *.
 assert (M:5<=m) by (unfold m,muL;lia).
 assert (Hb:0<b) by (unfold b;apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 assert (Hc:0<c) by (unfold c;apply Z.mul_pos_pos;nia).
 assert (D:N*(4*m-A*m^2)<=0) by (apply Z.mul_nonneg_nonpos;nia).
 assert (B:b+c<=2*(A*b)) by nia.
 assert (G:0<=A*b-c) by nia.
 assert (E:(N-1)*2*F*(A*b-c)<=2*F*N*(A*b)) by (apply Z.mul_le_mono_nonneg;nia).
 assert (W:2*(A*b)<=2*F*N*(A*b)).
 { apply Z.mul_le_mono_nonneg_r;nia. }
 lia.
Qed.
Lemma spread_size l : 2<=l -> 0<=spread l<=32*l^3.
Proof.
 intro L. unfold spread,muL. split.
 - apply Z.mul_nonneg_nonneg;nia.
 - replace (32*l^3) with (4*l*8*l^2) by ring.
   eapply Z.le_trans with (5*l*(5*l^2)).
   + apply Z.mul_le_mono_nonneg;nia.
   + assert (0<=l^3) by (apply Z.pow_nonneg;lia). nia.
Qed.
Local Opaque slope spread.
Lemma multiplier_bound l x :
 2<=l -> 1<=x ->
 multiplier l (128*x) (1024*x^2) <= 2^30*x^3*l^3*lamNext l^2.
Proof.
 intros L X. unfold multiplier.
 pose proof (broad_slope l (128*x) (1024*x^2) L ltac:(lia) ltac:(nia)) as B.
 pose proof (spread_size l L) as [C U].
 pose proof (lamNext_ge l L) as K.
 assert (A:0<4*(1024*x^2)*lamNext l*(128*x*(l*muL l^3))).
 { repeat match goal with |- 0<_*_=>apply Z.mul_pos_pos | |- 0<_^_=>apply Z.pow_pos_nonneg end;unfold muL;lia. }
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact C|exact B]|].
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[apply Z.lt_le_incl;exact A|exact U]|].
 replace (32*l^3*(4*(1024*x^2)*lamNext l*(128*x*(l*muL l^3)))) with
   (2^24*x^3*l^3*lamNext l*(l*muL l^3)) by ring.
 replace (2^30*x^3*l^3*lamNext l^2) with
   (2^24*x^3*l^3*lamNext l*(64*lamNext l)) by ring.
 apply Z.mul_le_mono_nonneg_l.
 - repeat match goal with |- 0<=_*_=>apply Z.mul_nonneg_nonneg | |- 0<=_^_=>apply Z.pow_nonneg end;lia.
 - unfold lamNext. set (m:=muL l).
   replace (64*(l*m)^2) with (l*m^2*(64*l)) by ring.
   replace (l*m^3) with (l*m^2*m) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;nia|unfold m,muL;lia].
Qed.
Local Opaque multiplier lamNext.
Lemma factor_bound P l : 2<=l ->
 factor P l <= 2^30*(4^Z.of_nat P)^3*l^3*lamNext l^2.
Proof.
 intro L. unfold factor.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2).
 - apply multiplier_bound;[exact L|apply (Z.pow_le_mono_r 4 0);lia].
 - rewrite <-Z.pow_mul_r by lia. change 1024 with (4^5).
   rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
