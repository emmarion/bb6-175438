From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e213_pair lin3e212_edge lin3e115_entry lin3e203_parent lin3e201_apply lin3e216_five lin3e216_room lin3e218_return lin3e92_crossz lin3e83_law lin3e37_lean lin3e92_inv lin3e220_merge lin3e38_l1c lin3e221_partial lin3e221_loop lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma upper_scales n :
 let ka:=level n in let z:=depth n in
 (PK ka+3<=z /\ S (countT ka)<=z /\ height ka<=z /\ sizeV (t0 n)<=z)%nat.
Proof. unfold level,depth,height,sizeM,PEof. lia. Qed.
Lemma small_rem ka i :
 (3<=ka)%nat -> valOK ka i 2 -> capK ka<=tokJ ka i 2 ->
 remT ka i 2<=8*p4 (PK ka).
Proof.
 intros K V C. destruct (remT_range ka K i 2 ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) C) as (_ & L & _).
 pose proof (regP ka K) as R. rewrite (AP_R _ R) in L.
 pose proof (L_A _ R). rewrite p4_eq. lia.
Qed.
Lemma small_start n a v rho k :
 let ka:=level n in EntryOKb ka a=true -> shortfall ka a v rho k ->
 Z.of_nat (massStart ka a v)<=64*p4 (depth n).
Proof.
 intros ka G (_ & _ & _ & Y & _).
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (tests ka a K G) as (_ & V & C & _).
 pose proof (small_rem _ _ K V C) as R.
 pose proof (OGPE_K ka K) as E.
 pose proof (regP ka K) as P.
 pose proof (L_A _ P) as L. pose proof (n_A _ P) as W.
 destruct (upper_scales n) as (D & T & _). fold ka in D,T.
 pose proof (compare_p4 _ (depth n) (Nat.le_trans _ _ _ (Nat.le_add_r _ _) D)) as A.
 pose proof (compare_p4 _ _ T) as B.
 rewrite <- p4_eq in W,L. unfold countT in B.
 unfold massStart,gainM,lin3e212_edge.margin,lin3e212_merge.debit.
 unfold family. set (x:=remT ka (i6K ka a) 2) in *.
 replace ((AvK ka+1)*x) with (AvK ka*x+x) by (rewrite Z.mul_add_distr_r,Z.mul_1_l;reflexivity).
 clear - E Y B A R W L. lia.
Qed.
