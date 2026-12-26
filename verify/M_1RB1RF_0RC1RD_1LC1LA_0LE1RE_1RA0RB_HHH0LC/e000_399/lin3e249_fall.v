From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e52_even.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b2_rle lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e240_finish lin3e249_guard lin3e249_range lin3e249_end lin3m2_ahalf lin3e249_pass lin3e190_merge lin3e234_fall lin3e249_room lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition overflow5 l f a := ls l (btoks []) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> WOv f *> 0inf.
Definition token5 q p D B :=
 let z:=p+q in let J:=trainValue4 q p (value q D) in
 (5+Z.of_nat (B+word5 p 0)+endV5 z J+lin3e190_merge.bias [] (final5 z) tE)%Z.
Lemma down5 q p D B l c :
 let z:=p+q in let I:=value q D in
 scales5 q p -> within5 q I ->
 left5 q p D B (blank5 z) l 0inf c ->
 exists a, (2<=a)%N /\ Z.of_N a=token5 q p D B /\
 c -[tm]->+ overflow5 l (final5 z) a.
Proof.
 intros z I H M (W & G & v & R & A & ->).
 destruct (train5_bounds _ _ _ H M) as (_ & L & U).
 assert (K:10<=z) by (destruct H as ((P & _) & _);unfold z;lia).
 set (J:=trainValue4 q p I) in *.
 destruct (room5 z J W G v K (conj L U) R) as (C & E).
 destruct (discard KE [] _ _ _ W v _ l 0inf ltac:(discriminate) C)
  as (s & m & h & _ & O & Y & T & Run).
 destruct (even_fall _ _ _ _ _ _ O Y T E) as (X & F & V).
 eexists. split;[exact F|]. split.
 - rewrite X. change (v+cl KE [] W+N.to_nat G=B+word5 p (blank5 z)) in A.
   unfold token5. fold z I J. pose proof (blank5_eq z).
   unfold full,net5,extra5,word5 in *. lia.
 - specialize (V l [] 0inf). unfold overflow3 in V. rewrite zeros_inf in V.
   unfold packet in Run. rewrite zeros_inf in Run. rewrite zeros_inf.
   exact (evstep_progress_trans _ _ _ _ Run V).
Qed.
Theorem overflowV q p D B l :
 scales5 q p -> within5 q (value q D) -> ready q D B ->
 exists a, (2<=a)%N /\ Z.of_N a=token5 q p D B /\
 point q D B l (lin3e52_even.fzV (S p) 0inf) -[tm]->+ overflow5 l (final5 (p+q)) a.
Proof.
 intros H M R.
 destruct (pass5 q p D B (blank5 (p+q)) l 0inf H ltac:(rewrite blank5_eq;lia) M R)
  as (c & T & A).
 rewrite zeros_inf in T.
 destruct (down5 q p D B l c H M A) as (a & F & E & V).
 exists a. exact (conj F (conj E (evstep_progress_trans _ _ _ _ T V))).
Qed.
