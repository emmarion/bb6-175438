From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e230_fire lin3e38_sz lin3e39_sz lin3e229_hit.
Import ListNotations.
From L3 Require Import lin3e239_charge lin3e214_end lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma high_price ka x g rho m s inc :
 (3<=ka)%nat -> 4*x<=4^Z.of_nat (upperP ka) ->
 0<=hitValue (upperP ka) x (Z.of_N g) -> fired ka x g rho m s inc ->
 Z.of_N g+Z.of_N m<=4096*p4 (upperP ka+upperP ka).
Proof.
 intros K U H (_ & O & _). unfold hitValue in H.
 pose proof (regP2 _ K) as R. fold (upperP ka) in R.
 set (P:=upperP ka) in *. pose proof (proj2 (charge_limits _ R)) as A.
 pose proof (A_big _ R) as B. pose proof (L_A _ R) as L.
 pose proof (n_A _ R) as D. pose proof (OGPE_R _ R) as E.
 rewrite p4plus,p4_eq. set (a:=4^Z.of_nat P) in *.
 assert (M:1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (T:128*a*x<=32*(a*a)).
 { replace (128*a*x) with (32*a*(4*x)) by ring.
   rewrite (Z.mul_assoc 32 a a). apply Z.mul_le_mono_nonneg_l;lia. }
 replace ((128*a+1)*x) with (128*a*x+x) in O by ring. lia.
Qed.
