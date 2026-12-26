From L3 Require lin3e27_geo lin3e302_pure lin3e302_slope lin3e39_inst lin3e566_weight.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e302_pure lin3e302_slope lin3e566_weight.
Local Open Scope Z_scope.
Lemma third_bits : 2^1785<=lam3^7*muL lam3^5.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Lemma third_scale : lamT 2=lamNext lam3.
Proof. reflexivity. Qed.
Local Opaque lamNext.
Lemma slope_low l A F :
 2<=l -> 128<=A -> 4<=F ->
 lamNext l*F*(A*(l*muL l^3))<=4*slope l A F.
Proof.
 intros L U V. pose proof (lamNext_ge l L) as T.
 unfold slope. set (m:=muL l) in *. set (b:=l*m^3) in *.
 set (c:=(A+1+4*l)*m^2) in *. set (N:=lamNext l) in *.
 assert (M:5<=m) by (unfold m,muL;lia).
 assert (M2:0<m^2) by (apply Z.pow_pos_nonneg;lia).
 assert (Eb:b=(l*m)*m^2) by (unfold b;ring).
 assert (LM:10<=l*m) by nia.
 set (X:=A*b).
 assert (EX:X=(A*(l*m))*m^2) by (unfold X;rewrite Eb;ring).
 assert (C2:2*c<=X).
 { rewrite EX. unfold c. rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[lia|]. nia. }
 assert (T1:X<=2*(X-c)) by lia.
 assert (T2:N<=2*(N-1)) by lia.
 assert (X0:0<=X) by (rewrite EX;apply Z.mul_nonneg_nonneg;[nia|lia]).
 assert (P1:N*X<=(2*(N-1))*(2*(X-c))) by (apply Z.mul_le_mono_nonneg;lia).
 assert (P2:2*F*(N*X)<=2*F*((2*(N-1))*(2*(X-c)))) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (P3:4*(A*m^2)<=F*X).
 { rewrite EX. replace (F*(A*(l*m)*m^2)) with ((F*(l*m))*(A*m^2)) by ring.
   apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|nia]. }
 assert (P4:N*(4*(A*m^2))<=N*(F*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (B0:0<=b) by (rewrite Eb;apply Z.mul_nonneg_nonneg;lia).
 assert (C0:0<=c) by (unfold c;apply Z.mul_nonneg_nonneg;lia).
 assert (NM:0<=N*m) by (apply Z.mul_nonneg_nonneg;lia).
 fold X.
 replace ((N-1)*2*F*(X-c)+b+c+N*(4*m-A*m^2)) with
   ((N-1)*2*F*(X-c)+b+c+4*(N*m)-N*(A*m^2)) by ring.
 replace (2*F*(2*(N-1)*(2*(X-c)))) with (4*((N-1)*2*F*(X-c))) in P2 by ring.
 replace (N*F*X) with (N*(F*X)) by ring.
 replace (2*F*(N*X)) with (2*(N*(F*X))) in P2 by ring.
 replace (N*(4*(A*m^2))) with (4*(N*(A*m^2))) in P4 by ring.
 lia.
Qed.
Lemma spread_low l : 2<=l -> 4*(l^2*muL l)<=spread l.
Proof.
 intro L. unfold spread. set (m:=muL l). assert (M:5<=m) by (unfold m,muL;lia).
 replace (4*(l^2*m)) with ((4*l)*(l*m)) by ring.
 apply Z.mul_le_mono_nonneg;nia.
Qed.
Local Opaque slope spread.
Lemma factor_low P l : 2<=l ->
 2^17*(4^Z.of_nat P)^3*(lamNext l*(l^3*muL l^4))<=factor P l.
Proof.
 intro L. unfold factor,multiplier.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2)
   by (rewrite <-Z.pow_mul_r by lia;change 1024 with (4^5);rewrite <-Z.pow_add_r by lia;f_equal;lia).
 set (x:=4^Z.of_nat P). assert (X:1<=x) by (apply (Z.pow_le_mono_r 4 0);lia).
 pose proof (slope_low l (128*x) (1024*x^2) L ltac:(lia) ltac:(nia)) as S.
 pose proof (spread_low l L) as Sp. pose proof (lamNext_ge l L) as T.
 set (m:=muL l) in *. assert (M:5<=m) by (unfold m,muL;lia).
 set (N:=lamNext l) in *. set (sl:=slope l (128*x) (1024*x^2)) in *. set (sp:=spread l) in *.
 assert (A0:0<=N*(1024*x^2)*(128*x*(l*m^3))).
 { repeat apply Z.mul_nonneg_nonneg;try lia;apply Z.pow_nonneg;lia. }
 assert (S0:0<=sl) by lia.
 assert (Q0:0<=4*(l^2*m)) by (repeat apply Z.mul_nonneg_nonneg;try lia;apply Z.pow_nonneg;lia).
 assert (H:(4*(l^2*m))*(N*(1024*x^2)*(128*x*(l*m^3)))<=sp*(4*sl)) by (apply Z.mul_le_mono_nonneg;lia).
 replace (4*(l^2*m)*(N*(1024*x^2)*(128*x*(l*m^3)))) with (4*(2^17*x^3*(N*(l^3*m^4)))) in H by ring.
 replace (sp*(4*sl)) with (4*(sp*sl)) in H by ring. lia.
Qed.
Local Opaque factor.
Lemma child_low P l V : 2<=l -> 0<=V ->
 2^17*(4^Z.of_nat P)^3*(lamNext l*(l^6*muL l^5))*V<=childWeight P l V.
Proof.
 intros L B. unfold childWeight. pose proof (factor_low P l L) as F.
 set (m:=muL l) in *. assert (M:5<=m) by (unfold m,muL;lia).
 replace (2^17*(4^Z.of_nat P)^3*(lamNext l*(l^6*m^5))*V) with
   (2^17*(4^Z.of_nat P)^3*(lamNext l*(l^3*m^4))*(m*(l^3*V))) by ring.
 apply Z.mul_le_mono_nonneg_r;[|exact F].
 apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact B]].
Qed.
Local Opaque lam3 childWeight.
Local Transparent lin3e83_law.pK.
