From L3 Require lin3e105_skel lin3e111_marg lin3e27_merge lin3e42_fast lin3e707_cost lin3e714_train lin3e722_cap lin3e722_gap lin3e93_sweep lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_train.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_gap lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Lemma square_scale P :
 p4 (2*P+1)=(4*(p4 P*p4 P))%Z /\ p4 (2*P+4)=(256*(p4 P*p4 P))%Z /\ p4 (2*P+3)=(64*(p4 P*p4 P))%Z.
Proof.
 replace (2*P+4) with (S (S (S (2*P+1)))) by lia. replace (2*P+3) with (S (S (2*P+1))) by lia.
 rewrite !p4S'. replace (2*P+1) with (S (P+P)) by lia. rewrite p4S',!p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia.
 lia.
Qed.
Lemma gap_large2 P b q :
 RegA P -> P mod 4=0 -> 128<=P -> (0<=b<=11*4^Z.of_nat P /\ b mod 4=3)%Z -> q<=limit (2*P+1) ->
 let G:=Z.to_N ((128*4^Z.of_nat P+1)*b+OGc (S P) (KR P) true) in
 (BQ q<=Z.of_N G<=64*p4 (2*P+4))%Z /\ rN G=1.
Proof.
 intros R D L ((B0 & B1) & B2) Q G.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as E. cbv zeta in O.
 pose proof (small_cost (2*P+1) q ltac:(lia) Q) as C.
 destruct (square_scale P) as (S1 & S4 & _). rewrite S1 in C. rewrite S4.
 pose proof (big_price P L) as Bp. rewrite p4_eq in *.
 set (A:=(4^Z.of_nat P)%Z) in *. set (O1:=OGc (S P) (KR P) true) in *.
 assert (J:(0<=(128*A+1)*b+O1)%Z) by nia.
 unfold G. split.
 - rewrite (Z2N.id _ J). split;[nia|nia].
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,(Z2N.id _ J). change (Z.of_N 4) with 4%Z.
   assert (A4:exists a,A=(4*a)%Z).
   { unfold A. destruct P as [|P'];[lia|]. exists (4^Z.of_nat P')%Z.
     rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
   destruct A4 as [a A4].
   pose proof (Z.div_mod b 4 ltac:(lia)) as Db. pose proof (Z.div_mod O1 4 ltac:(lia)) as Do.
   replace ((128*A+1)*b+O1)%Z with (1+(128*a*b+b/4+O1/4+1)*4)%Z by lia.
   rewrite Z_mod_plus_full. reflexivity.
Qed.
