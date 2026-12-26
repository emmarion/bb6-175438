From L3 Require lin3e27_geo lin3e302_pure lin3e302_slope lin3e39_inst lin3e566_weight lin3e9_inv.
From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e566_weight lin3e302_pure lin3e302_slope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT kapT cT lin3e38_lvl.PL mZ lin3e35_kap.P0K lin3e35_kap.PbK.
Definition gainDown l := slope l 0 0*muL l*l^3.
Definition offsetAt h l V A := exists q,15*V= -(l-1)*A+q*mZ h.
Lemma slope_origin l h P :
 (h<P)%nat -> exists t,
 slope l (128*4^Z.of_nat P) (4^Z.of_nat (2*P+5))=
 slope l 0 0+t*mZ h.
Proof.
 intro H. destruct (pow4_div (S h) P H) as [u U].
 destruct (pow4_div (S h) (2*P+5) ltac:(lia)) as [v V].
 change (4^Z.of_nat P=u*mZ h) in U.
 change (4^Z.of_nat (2*P+5)=v*mZ h) in V.
 rewrite U,V.
 exists ((lamNext l-1)*2*v*(128*(u*mZ h)*(l*muL l^3)-(128*(u*mZ h)+1+4*l)*muL l^2)
    +128*u*muL l^2-lamNext l*128*u*muL l^2).
 unfold slope. ring.
Qed.
Lemma offset_child h P l V A :
 (h<P)%nat -> offsetAt h l V A ->
 offsetAt h (lamNext l) (childWeight P l V) (gainDown l*A).
Proof.
 intros H [q E]. destruct (slope_origin l h P H) as [t T].
 unfold childWeight,factor,lin3e302_pure.multiplier. rewrite T.
 assert (L:lamNext l-1=spread l*(l-1)) by (unfold spread,lamNext,muL;ring).
 exists (spread l*muL l*l^3*(slope l 0 0*q+t*(15*V))).
 rewrite L. unfold gainDown.
 replace (15*(spread l*(slope l 0 0+t*mZ h)*(muL l*(l^3*V)))) with
    (spread l*muL l*l^3*(slope l 0 0+t*mZ h)*(15*V)) by ring.
 rewrite E. ring.
Qed.
