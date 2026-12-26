From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e27_merge lin3e9_unit lin3e9_inv lin3e35_wok lin3e38_sz lin3e223_place lin3e38_k2 lin3e227_upper lin3e37_winc.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition hitCost P b c :=
 (128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true-4+4*c-KR P-tollL P.
Definition hitValue P d g :=
 128*4^Z.of_nat P*d+PEc (S P) (KR P) true-(g-4)+(4*Z.of_nat (2*S P+2)+8).
Definition hitY P b c d :=
 4^Z.of_nat P*(32+128*(d-b))-15*Z.of_nat P-26-b-4*c.
Lemma hit_closed P b c d : RegSz P ->
 hitValue P d (hitCost P b c)=hitY P b c d.
Proof.
 intro H. unfold hitValue,hitCost,tollL,hitY.
 pose proof (EzR _ H). nia.
Qed.
Lemma hit_mod ka b c d :
 (3<=ka)%nat ->
 b mod mZ (ka+5)=c2K ka -> c mod mZ (ka+5)=c2K ka ->
 hitY (upperP ka) b c d mod mZ (ka+5)=
 (-15*Z.of_nat (upperP ka)-26-5*c2K ka) mod mZ (ka+5).
Proof.
 intros K B C. set (m:=mZ (ka+5)) in *.
 pose proof (P_ka ka K) as P. assert (H:0<m) by apply mZ_pos.
 destruct (pow_divide ka K 4 (Z.of_nat (S (ka+5))) (Z.of_nat (upperP ka))
   ltac:(unfold upperP,Pnx;lia)) as (u & E).
 change (4^Z.of_nat (upperP ka)=u*m) in E.
 pose proof (Z.div_mod b m ltac:(lia)) as J.
 pose proof (Z.div_mod c m ltac:(lia)) as L. rewrite B in J. rewrite C in L.
 unfold hitY. rewrite E.
 replace (u*m*(32+128*(d-b))-15*Z.of_nat (upperP ka)-26-b-4*c) with
  (-15*Z.of_nat (upperP ka)-26-5*c2K ka+
    (u*(32+128*(d-b))-b/m-4*(c/m))*m) by nia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma hit_band P b c d :
 RegSz P -> 0<=b<=d -> 0<=c -> 4*c<=4^Z.of_nat P -> 4*d<=4^Z.of_nat P ->
 0<=hitY P b c d /\ 2*hitY P b c d<=5*4^Z.of_nat (2*S P+2).
Proof.
 intros R B C T D. pose proof (A_big _ R). pose proof (n_A _ R).
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 unfold hitY. pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) D). nia.
Qed.
