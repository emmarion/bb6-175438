From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e252_poly lin3e252_formula.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma slope4_bounds a : 1000000<=a ->
 1000000*a^3<=slope4 a*weight4<=2^1064*a^3.
Proof.
 intro A. assert (L:a<=a^2) by nia. assert (Q:a^2<=a^3) by nia.
 unfold slope4,weight4. lia.
Qed.
Lemma amount4_bounds a p u k :
 1000000<=a -> 0<=p -> 3*p<=a ->
 0<=u -> 1<=k -> 2^1100*vL lam3 k u<=a ->
 let r:=amount4 a p u k in
 9*(4*p+8)+111<=r /\ 12*(4*p+8)+16+4*r<=65536*a^4.
Proof.
 intros A P Q U K B r. set (v:=vL lam3 k u) in *.
 assert (V:1<=v) by (unfold v,vL;rewrite lam3_num;lia).
 assert (J:0<=linear4 u k<=a) by (unfold v,vL in B;rewrite lam3_num in B;unfold linear4;lia).
 pose proof (slope4_bounds _ A) as S0a.
 assert (L:a<=a^3) by nia. assert (F:a<=a^4) by nia.
 pose proof (Z.mul_le_mono_nonneg_r _ _ v ltac:(lia) (proj2 S0a)) as T.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (a^3) ltac:(lia) B) as Y.
 replace (a^3*(2^1100*v)) with (2^1100*(a^3*v)) in Y by ring.
 replace (a^3*a) with (a^4) in Y by ring.
 rewrite <- (Z.mul_assoc (2^1064)) in T.
 assert (W:slope4 a*weight4<=slope4 a*weight4*v) by nia.
 unfold r,amount4. fold v. rewrite Z.mul_assoc with (n:=slope4 a). split;lia.
Qed.
