From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e302_slope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wide_difference l A :
 2<=l -> 128<=A ->
 let m:=muL l in
 A*lamNext l + A*m^2 <= A*(l*m^3)-(A+1+4*l)*m^2.
Proof.
 intros L U m. unfold lamNext. fold m.
 assert (M:2*l<=m) by (unfold m,muL;lia).
 assert (D:l^2+1<=l*m-1-l) by nia.
 assert (E:A*l^2+A<=A*(l*m)-(A+1+4*l)).
 { pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) D). nia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ (m^2) ltac:(nia) E). nia.
Qed.
Lemma slope_floor l A F : 2<=l -> 128<=A -> 1<=F ->
 F*A*lamNext l^2<=slope l A F.
Proof.
 intros L U V. pose proof (wide_difference _ _ L U) as H.
 pose proof (lamNext_ge l L) as T.
 unfold slope. cbv zeta in H |- *. set (m:=muL l) in *. set (b:=l*m^3) in *.
 set (c:=(A+1+4*l)*m^2) in *. set (N:=lamNext l) in *.
 assert (M:5<=m) by (unfold m,muL;lia).
 assert (Hb:0<b) by (unfold b;apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 assert (Hc:0<c) by (unfold c;apply Z.mul_pos_pos;nia).
 clearbody b c m N.
 assert (E:N*F<=(N-1)*2*F) by nia.
 assert (X:0<=A*m^2) by (apply Z.mul_nonneg_nonneg;nia).
 assert (B:N*F*(A*N+A*m^2)<=(N-1)*2*F*(A*b-c)).
 { apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact E|nia|exact H]. }
 assert (G:N*(A*m^2)<=N*F*(A*m^2)) by (apply Z.mul_le_mono_nonneg_r;[exact X|clear - T V;nia]).
 nia.
Qed.
