From L3 Require lin3e20_zone lin3e27_geo lin3e302_positive lin3e302_pure lin3e302_slope lin3e305_room lin3e39_inst lin3e41_tow lin3e42_fast lin3e503_direct lin3e522_pattern lin3e9_inv lin3e9_unit lin3h32_line.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e20_zone lin3e9_inv lin3e27_geo lin3e302_slope lin3e302_pure lin3e42_fast lin3h32_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Lemma slope_top l A F : 2<=l -> 4<=A -> 1<=F ->
 lin3e302_slope.slope l A F<=(lamNext l-1)*(2*F*A*(l*muL l^3)).
Proof.
 intros L HA HF. unfold lin3e302_slope.slope. cbv zeta.
 set (m:=muL l). assert (M5:5<=m) by (unfold m,muL;lia).
 assert (EL:lamNext l=(l*m)^2) by reflexivity.
 set (LL:=lamNext l) in *.
 assert (LM:10<=l*m) by nia.
 assert (L1:l*m<=LL-1) by (rewrite EL;nia).
 set (b:=l*m^3). set (c:=(A+1+4*l)*m^2).
 assert (M2:1<=m^2) by nia.
 assert (C1:m^2<=c) by (unfold c;nia).
 assert (B1:b<=(LL-1)*c).
 { unfold b. replace (l*m^3) with ((l*m)*m^2) by ring.
   apply Z.mul_le_mono_nonneg;lia. }
 assert (X0:0<=(LL-1)*c) by (apply Z.mul_nonneg_nonneg;lia).
 assert (X1:(LL-1)*c<=(LL-1)*c*F) by nia.
 assert (C2:c<=(LL-1)*c) by nia.
 assert (N0:LL*(4*m-A*m^2)<=0).
 { apply Z.mul_nonneg_nonpos;[lia|]. nia. }
 replace ((LL-1)*2*F*(A*b-c)) with ((LL-1)*(2*F*A*b)-2*((LL-1)*c*F)) by ring.
 lia.
Qed.
Lemma seven_top l : 2<=l -> 2*lin3e302_slope.spread l*(l*muL l^3)<=2560*l^7.
Proof.
 intro L. unfold lin3e302_slope.spread,muL.
 assert (A:4*l+1<=5*l) by lia. assert (B:l*(4*l-3)+1<=4*l^2) by nia.
 assert (C:(4*l-3)^3<=64*l^3).
 { replace (64*l^3) with ((4*l)^3) by ring. apply Z.pow_le_mono_l. lia. }
 assert (C0:0<=(4*l-3)^3) by (apply Z.pow_nonneg;lia).
 assert (D:(4*l+1)*(l*(4*l-3)+1)<=5*l*(4*l^2)) by (apply Z.mul_le_mono_nonneg;nia).
 replace (2560*l^7) with (2*(5*l*(4*l^2))*(l*(64*l^3))) by ring.
 apply Z.mul_le_mono_nonneg;[nia|lia|nia|].
 apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma size_alg (LL r fV p Y B:Z) : 2<=LL -> 0<=p -> 0<=Y -> 1<=B ->
 (LL-1)*r<=fV -> fV<=(LL-1)*(335544320*(p^3*Y)) -> 2^39*Y*B<=p ->
 4*r<=p^4 /\ 1024*B*fV<=(LL-1)*p^4.
Proof.
 intros L P0 Y0 B1 E1 E2 T.
 assert (P3:0<=p^3) by (apply Z.pow_nonneg;exact P0).
 assert (Z3:0<=p^3*Y) by (apply Z.mul_nonneg_nonneg;assumption).
 assert (T3:p^3*(2^39*Y*B)<=p^3*p) by (apply Z.mul_le_mono_nonneg_l;assumption).
 replace (p^3*p) with (p^4) in T3 by ring.
 replace (p^3*(2^39*Y*B)) with (549755813888*((p^3*Y)*B)) in T3 by ring.
 assert (YB:p^3*Y<=(p^3*Y)*B) by nia.
 split.
 - assert (R:r<=335544320*(p^3*Y)) by (apply (Z.mul_le_mono_pos_l _ _ (LL-1));lia). lia.
 - assert (X:1024*B*fV<=1024*B*((LL-1)*(335544320*(p^3*Y)))) by (apply Z.mul_le_mono_nonneg_l;lia).
   replace (1024*B*((LL-1)*(335544320*(p^3*Y)))) with ((LL-1)*(343597383680*((p^3*Y)*B))) in X by ring.
   assert (X2:(LL-1)*(343597383680*((p^3*Y)*B))<=(LL-1)*p^4) by (apply Z.mul_le_mono_nonneg_l;lia).
   lia.
Qed.
Lemma link_size P l k V r B :
 2<=l -> 0<=lin3e39_inst.kapLv l k P -> 0<=V -> 1<=B ->
 vL (lamNext l) (lin3e39_inst.kapLv l k P) r=factor P l*V ->
 2^39*(l^7*V)*B<=4^Z.of_nat P ->
 4*r<=(4^Z.of_nat P)^4 /\ 1024*B*(factor P l*V)<=(lamNext l-1)*(4^Z.of_nat P)^4.
Proof.
 intros L K0 V0 B1 E T. unfold factor,lin3e302_pure.multiplier in *.
 assert (F5:4^Z.of_nat (2*P+5)=1024*(4^Z.of_nat P)^2).
 { replace (Z.of_nat (2*P+5)) with (5+Z.of_nat P*2) by lia. rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. }
 assert (PA:1<=4^Z.of_nat P) by (apply (Z.pow_le_mono_r 4 0);lia).
 set (p:=4^Z.of_nat P) in *.
 set (A:=128*p) in *. set (F:=4^Z.of_nat (2*P+5)) in *.
 assert (PF:1<=F) by (rewrite F5;nia).
 pose proof (slope_top l A F L ltac:(unfold A;lia) PF) as S.
 pose proof (seven_top l L) as S7.
 pose proof (lamNext_ge l L) as LG.
 assert (SP:0<=lin3e302_slope.spread l) by (unfold lin3e302_slope.spread,muL;nia).
 unfold vL in E.
 set (LL:=lamNext l) in *. set (sp:=lin3e302_slope.spread l) in *. set (sl:=lin3e302_slope.slope l A F) in *.
 set (bb:=l*muL l^3) in *.
 assert (E1:(LL-1)*r<=sp*sl*V) by lia.
 assert (E2:sp*sl*V<=(LL-1)*(sp*(2*F*A*bb)*V)).
 { replace ((LL-1)*(sp*(2*F*A*bb)*V)) with (sp*((LL-1)*(2*F*A*bb))*V) by ring.
   apply Z.mul_le_mono_nonneg_r;[exact V0|]. apply Z.mul_le_mono_nonneg_l;[exact SP|exact S]. }
 assert (E3:sp*(2*F*A*bb)*V<=2560*l^7*(A*F)*V).
 { apply Z.mul_le_mono_nonneg_r;[exact V0|].
   replace (sp*(2*F*A*bb)) with (2*sp*bb*(A*F)) by ring.
   apply Z.mul_le_mono_nonneg_r;[unfold A;nia|exact S7]. }
 assert (E4:2560*l^7*(A*F)*V=335544320*(p^3*(l^7*V))) by (unfold A;rewrite F5;ring).
 assert (Y0:0<=l^7*V) by (apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact V0]).
 apply (size_alg LL r (sp*sl*V) p (l^7*V) B LG ltac:(lia) Y0 B1 E1);[|exact T].
 eapply Z.le_trans;[exact E2|]. apply Z.mul_le_mono_nonneg_l;[lia|]. rewrite <-E4. exact E3.
Qed.
Lemma ok_class d r : LvD d -> dent d=false -> dk0 d=dh d -> (4<=dP d)%nat ->
 dlo d<=r<=dM d -> r mod mZ (dh d)=dc d -> okG d r.
Proof.
 destruct d as [cl P h c l k lo M ent k0 D kc jc kk]. cbn [dent dk0 dh dP dlo dM dc].
 intros L -> -> H X R. unfold LvD in L. cbn [dcl dP dh dc dlam dkap dlo dM dent dk0 dD0] in L.
 pose proof L as (_ & _ & Cl & L0 & Land & _ & E & W & B & D0 & U & _ & _ & _ & G).
 pose proof (Land _ R X) as A.
 assert (MT:lin3e503_direct.merge_test P D r)
   by exact (lin3e522_pattern.any_pattern P H (KR P) D eq_refl E B _ h h c r Cl ltac:(lia) A G ltac:(lia) R W).
 unfold okG. cbn [dlo dM dcl dP dD0]. split;[exact X|]. split;[exact A|exact MT].
Qed.
Theorem next_ok e e1 V V0 v v0 B :
 let P:=dP e in let l:=dlam e in let k:=dkap e in
 LvD e1 -> dent e1=false -> dk0 e1=dh e1 -> dP e1=Pnx P -> dlam e1=lamNext l -> dkap e1=lin3e39_inst.kapLv l k P ->
 dM e1=(4^Z.of_nat (dP e1)-(12*Z.of_nat (dP e1)+16))/4 -> dlo e1<=4^Z.of_nat P ->
 RegA P -> 2<=l -> 0<=dkap e1 -> 1<=B ->
 vL (dlam e1) (dkap e1) v=factor P l*V -> vL (dlam e1) (dkap e1) v0=factor P l*V0 -> 0<=V0<=V -> 4^Z.of_nat P<=v0 ->
 2^39*(l^7*V)*B<=4^Z.of_nat P ->
 v mod mZ (dh e1)=dc e1 ->
 okG e1 v /\ 1024*B*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4.
Proof.
 intros P l k HD He Hk EP El Ek EM Lo R L K0 B1 M M0 VV Lo0 T Cl.
 pose proof (lin3e302_positive.factor_pos P l L) as FP.
 assert (O:v0<=v).
 { assert (X:factor P l*V0<=factor P l*V) by (apply Z.mul_le_mono_nonneg_l;lia).
   rewrite <-M,<-M0 in X. unfold vL in X. pose proof (lamNext_ge l L) as LG. rewrite El in *.
   apply (Z.mul_le_mono_pos_l _ _ (lamNext l-1));lia. }
 rewrite El,Ek in M.
 destruct (link_size P l k V v B L ltac:(rewrite <-Ek;exact K0) ltac:(lia) B1 M T) as (S1 & S2).
 split.
 - apply (ok_class e1 v HD He Hk);[rewrite EP;unfold Pnx;lia| |exact Cl].
   split;[lia|]. rewrite EM,EP.
   assert (YP:4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4).
   { unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by lia.
     rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. }
   pose proof (lin3e305_room.wide_size (Pnx P) (proj2 (proj2 R))) as WS.
   assert (P4:0<=(4^Z.of_nat P)^4) by (apply Z.pow_nonneg;lia).
   apply Z.div_le_lower_bound;lia.
 - rewrite El,Ek,M. exact S2.
Qed.
