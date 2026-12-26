From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3e35_kap lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e89_tokj lin3e83_law lin3e92_inv lin3e9_inv lin3e484_both lin3e484_pre lin3e9_unit lin3e20_asc lin3s3_ret lin3e493_land lin3e493_tail lin3e494_front.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma next_gap ka i j : 6<=ka -> 2<=j -> 2*(S j)+5<=i+2<=12*ka ->
 (remT ka (i+2) (S j)=tokJ ka i j-6+4*remT ka (i+2) j-KR (PK ka))%Z.
Proof.
 intros K J I.
 pose proof (proj1 (early_data ka (i+2) j K J ltac:(lia))) as E.
 pose proof (proj1 (early_data ka (i+2) (S j) K ltac:(lia) ltac:(lia))) as F.
 pose proof (trail_law ka (i+2) _ 1 j _ J ltac:(lia) E) as T.
 replace (i+2-2) with i in T by lia.
 apply (f_equal (fun l=>nth 1 l 0%Z)) in T.
 change (KR (PK ka)+6-3*(tokJ ka i j-6+4*remT ka (i+2) j-KR (PK ka))=tokJ ka (i+2) (S j))%Z in T.
 lia.
Qed.
Theorem follow ka i t l G r :
 6<=ka -> 2*(2+t)+5<=i+2<=12*ka -> 2+t<=9 -> (4096<=G)%N ->
 let a:=i+2 in let P:=PK ka in let z:=remT ka a (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z /\
 before_child ka a l (trail (each ka i t) G r) -[tm]->*
 Arr l (stripe ka a t) P s n (G-4) r.
Proof.
 revert G r. induction t as [|t IH];intros G r K I J H a P z s n;
 assert (HP:1<=P) by (unfold P,PK;lia).
 - change (2+0) with 2 in (value of z).
   destruct (early_data ka a 2 K ltac:(lia) ltac:(unfold a;lia)) as (T & [L _] & _).
   assert (Z:(0<=z)%Z) by (unfold z;lia).
   pose proof (early_land ka a 2 K ltac:(lia) (supported 2 ltac:(lia)) ltac:(unfold a;lia)) as D.
   fold z P in D.
   destruct (e9_child P HP _ D) as (B & _ & U & V & Run).
   rewrite Z2N.id in U,V by exact Z. rewrite <-(KR_KU _ HP) in U. fold s n in B,U,V,Run.
   split;[exact Z|]. split;[exact B|]. split;[lia|]. split;[exact V|].
   specialize (Run (ls l [2;Z.to_nat (amount ka a)]) G r H).
   replace (N.to_nat (Z.to_N z)) with (Z.to_nat z) in Run by lia.
   change (stripe ka a 0) with [Z.to_N (amount ka a)]. unfold Arr.
   change (btoks [Z.to_N (amount ka a)]) with [2;N.to_nat (Z.to_N (amount ka a))].
   replace (N.to_nat (Z.to_N (amount ka a))) with (Z.to_nat (amount ka a)) by lia.
   exact Run.
 - set (j:=2+t). set (x:=Z.to_N (tokJ ka i j)).
   destruct (old_token ka i j K ltac:(unfold j;lia) ltac:(unfold j;lia)) as [A X]. fold x in A,X.
   destruct (IH (x-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r) K ltac:(lia) ltac:(lia) ltac:(lia))
     as (R & B & E & V & Run).
   fold a P j in R,B,E,V,Run.
   set (b:=exS P (Z.to_N (remT ka a j))) in *.
   set (c:=exN P (Z.to_N (remT ka a j))) in *.
   change (2+S t) with (S j) in (value of z).
   destruct (early_data ka a (S j) K ltac:(lia) ltac:(unfold a,j;lia)) as (_ & [L _] & _).
   assert (Z:(0<=z)%Z) by (unfold z;lia).
   pose proof (early_land ka a (S j) K ltac:(lia) (supported (S j) ltac:(unfold j;lia)) ltac:(unfold a,j;lia)) as D.
   fold z P in D.
   pose proof (next_gap ka i j K ltac:(unfold j;lia) ltac:(unfold j;lia)) as Y. fold a P z in Y.
   assert (F:(x-2-4-bOf (S P) b)%N=Z.to_N z) by lia.
   rewrite <-F in D.
   destruct (e9_unit P HP b c (x-2-4)%N G (ls l (btoks (stripe ka a t))) r B ltac:(lia) D H)
    as (S1 & _ & U & Q & Path).
   rewrite F in S1,U,Q,Path. rewrite Z2N.id in U,Q by exact Z.
   fold s n in S1,U,Q,Path. rewrite <-(KR_KU _ HP) in U.
   split;[exact Z|]. split;[exact S1|]. split;[lia|]. split;[exact Q|].
   rewrite extend_list,trail_join. eapply evstep_trans;[exact Run|].
   rewrite extend_stripe. unfold Arr. fold j.
   pose proof (proj1 (early_data ka a j K ltac:(unfold j;lia) ltac:(unfold a,j;lia))) as T. fold P in T.
   change (btoks (Z.to_N (tokJ ka a j)::stripe ka a t)) with
    ([2;N.to_nat (Z.to_N (tokJ ka a j))]++btoks (stripe ka a t)).
   rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka a j))) with (6+3*N.to_nat b+N.to_nat c) by lia.
   exact Path.
Qed.
