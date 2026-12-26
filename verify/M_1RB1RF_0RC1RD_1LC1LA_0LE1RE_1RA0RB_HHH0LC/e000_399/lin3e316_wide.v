From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e38_lvl lin3e9_unit lin3e15_ucls lin3e15_cross lin3e40_lvg lin3e38_sz lin3e38_lvk lin3e40_reg lin3e40_l3 lin3e40_w3.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wide d :=
 RegSz (dP d) /\ dlo d=Z.of_N (RloG (dcl d) (dP d)) /\
 0<=uD (dcl d)<=1000 /\
 WokG (AP (dP d)) (dcl d) (dP d) (dh d) (dc d)=true.
Lemma wide_middle ka a b c : (3<=ka)%nat -> wide (d3K ka a b c).
Proof.
 intro K. split;[exact (regPL ka 2 K)|]. split;[reflexivity|].
 exact (conj uD_cz3 (wokG3_K ka K)).
Qed.
Lemma wide_bounds P :
 RegSz P ->
 4^Z.of_nat P<=AP P /\
 AP P+1000<2*4^Z.of_nat (S P) /\
 4100<=KR P+4-3*AP P.
Proof.
 intro R. pose proof (proj1 R) as H. pose proof (L_A P R).
 pose proof (lin3e38_sz.A_big P R). pose proof (lin3e38_lvk.p4_lin P ltac:(lia)).
 rewrite (KR_R P R),(AP_R P R),Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem wide_properties d :
 LvD d -> wide d ->
 let P:=dP d in
 dM d<=AP P /\
 LandOb (dcl d) P (dh d) (dc d) (dlo d) (AP P) /\
 (forall r,dlo d<=r<=AP P -> 4100<=KR P+4-3*r).
Proof.
 intros L (R & Low & U & W) P.
 destruct L as (_ & _ & Cl & LO & _ & _ & _ & _ & _ & A & B & _).
 destruct (wide_bounds P R) as (Y & Z0 & F).
 pose proof (uOK_ub _ (proj1 Cl)) as E. fold P in A,B.
 split;[lia|]. split;[|intros;lia].
 apply LandOb_W;[exact W|exact LO|].
 intros r [H T]. rewrite Low in H. fold P in H. split;[exact H|].
 unfold RloG in H. lia.
Qed.
