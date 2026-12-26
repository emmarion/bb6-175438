From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r19_jump lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e213_train lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_five lin3e217_train lin3e216_room lin3e218_return lin3e214_ceiling lin3e104_cst lin3e27_merge lin3e212_cost lin3e9_unit lin3e220_boundary lin3e221_loop lin3e223_place lin3e224_guard lin3e224_cross lin3e38_fin lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition upperDebt ka d y :=
 lin3e212_merge.debit (upperP ka) d+4-Z.of_nat y.
Lemma high_eq ka : qHigh ka=PEof (upperP ka).
Proof. unfold qHigh,PEof. lia. Qed.
Lemma far_scales n :
 (depth n+5<=qHigh (level n))%nat.
Proof.
 destruct (older_sizes n) as (H & _). unfold depth,height in *.
 destruct (ranges (S (S n)+2) ltac:(lia)) as (_ & _ & X). unfold qHigh,level,upperP,Pnx,sizeM,PEof in *. lia.
Qed.
Lemma higher_short n d y :
 let ka:=level n in let q:=qHigh ka in
 upperOK ka d -> (4<=y)%nat -> Z.of_nat y<=120*p4 (depth n) ->
 let D:=upperDebt ka d y in
 p4 q<=2*D /\ 2*D<3*p4 q.
Proof.
 intros ka q (_ & L & B & _) Y U D.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 assert (S1:SzOK (upperP ka)) by exact (szPL ka 1 K).
 assert (P:0<=d) by (unfold lo2K in L;lia).
 pose proof (merge_floor _ S1 d P) as A.
 pose proof (ceiling _ S1 d ltac:(unfold upperP,Pnx;lia)
   ltac:(unfold D02K in B;lia)) as C.
 pose proof (far_scales n) as F. fold ka q in F.
 replace (depth n+5)%nat with (S (S (S (S (S (depth n)))))) in F by lia.
 pose proof (compare_p4 _ _ F) as T. rewrite !fourS in T.
 pose proof (four_pos (depth n)).
 unfold D,upperDebt,lin3e212_merge.debit,q. unfold q in T.
 rewrite high_eq in T |- *. rewrite !p4_eq in T,U,H |- *. clear - T U H A C Y. rewrite p4_eq in T. lia.
Qed.
Definition upperMass ka d y :=
 let P:=upperP ka in
 Z.to_nat (d+OGc (S P) (KR P) true-PEc (S P) (KR P) true-7+Z.of_nat y).
Lemma high_values ka d y rho m :
 highPaid ka d rho m -> (4<=y)%nat ->
 let q:=qHigh ka in let F:=evenF q in
 (rho<=maxSN F)%N /\
 debt q rho (y-4)=upperDebt ka d y /\
 mass F rho (N.to_nat m) (y-4)=upperMass ka d y.
Proof.
 intros (I & D & O) Y q F.
 assert (J:(rho<=maxSN F)%N) by (change (rho<=LpN (qHigh ka)-1)%N;lia).
 split;[exact J|].
 unfold demand in D. rewrite <- high_eq in D.
 split.
 - unfold debt,upperDebt,q,evenF. lia.
 - pose proof (used_psi F rho rho (or_introl eq_refl) J (N.le_refl _)) as E.
   rewrite N.sub_diag in E. unfold lin3e212_merge.debit in D.
   rewrite <- high_eq in D. fold (evenF (qHigh ka)) in D. fold q F in D.
   unfold mass,upperMass. cbv zeta.
   replace ((128*4^Z.of_nat (upperP ka)+1)*d)
     with (128*4^Z.of_nat (upperP ka)*d+d) in O
     by (rewrite Z.mul_add_distr_r,Z.mul_1_l;reflexivity).
   unfold psi in E,D. clear - Y E D O. lia.
Qed.
