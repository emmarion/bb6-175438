From Coq Require Import List Arith ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e15_ucls lin3e41_tow lin3e573_order lin3e316_wide lin3e27_geo lin3e555_order.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition durable d r u :=
 forall v i,u<=v -> i<=u/2 -> (dlo d<=valueAt d r v i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r v i)).
Lemma aged_mark d r v i :
 LvD d -> i<=v ->
 (valueAt d r (S v) i=dlam d*valueAt d r v i+dkap d)%Z.
Proof.
 intros D I.
 assert (E:(capital d (valueAt d r (S v) i)=dlam d*capital d (valueAt d r v i))%Z).
 { rewrite !mass_mark by (exact D || lia). unfold gainAt.
   replace (S v-i) with (S (v-i)) by lia.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 pose proof (proj1 (proj2 D)) as L. unfold capital,vL in E.
 apply (Z.mul_reg_l _ _ (dlam d-1) ltac:(lia)). nia.
Qed.
Local Open Scope Z_scope.
Lemma next_digit l b c m x :
 0<m -> (b+(l-1)*c) mod m=0 -> x mod m=c -> (l*x+b) mod m=c.
Proof.
 intros M F X. apply Z.mod_divide in F;[|lia]. destruct F as [t T].
 replace (l*x+b) with (x+(t+(l-1)*(x/m))*m).
 - rewrite Z.mod_add by lia. exact X.
 - pose proof (Z.div_mod x m ltac:(lia)) as A. rewrite X in A.
   replace ((t+(l-1)*(x/m))*m) with (t*m+(l-1)*(m*(x/m))) by ring.
   rewrite <-T. replace (m*(x/m)) with (x-c) by lia. ring.
Qed.
Local Open Scope nat_scope.
Theorem later_aligned d r u :
 LvD d -> wide d -> ((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z ->
 (forall i,i<=u/2 -> (valueAt d r u i mod mZ (dh d)=dc d)%Z) ->
 durable d r u.
Proof.
 intros D W R Init v i H I X.
 refine (proj1 (proj2 (wide_properties _ D W)) _ _ X).
 clear X. induction H as [|v H IH];[exact (Init _ I)|].
 rewrite aged_mark by (exact D || (pose proof (Nat.Div0.mul_div_le u 2);lia)).
 exact (next_digit _ _ _ _ _ (mZ_pos _) R IH).
Qed.
