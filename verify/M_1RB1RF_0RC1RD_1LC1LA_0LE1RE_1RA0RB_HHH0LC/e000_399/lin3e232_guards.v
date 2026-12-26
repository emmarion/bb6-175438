From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e224_guard lin3e38_fin lin3e226_space lin3e227_relay lin3e227_upper lin3e38_up lin3e228_free lin3e228_loop lin3e228_two lin3e229_facts lin3e229_trails lin3e230_tight lin3e232_short lin3e232_high lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem train_guards n y a i t j :
 let ka:=level n in let st:=afterL ka a (N.of_nat (y-2)) in
 let i1:=nextEight i in let t1:=twoExtra t in
 let i2:=nextEight i1 in let t2:=twoExtra t1 in
 let st1:=advance ka i t st in let st2:=twoTurns ka i t st in
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z ->
 upperOK ka a -> window ka i t (S (S j)) -> 2<=j ->
 Aligned ka i t st -> Aligned ka i1 t1 st1 -> Aligned ka i2 t2 st2 ->
 funded ka y st2 /\ tooShort ka st2 /\ smallWindow ka (balanceAt ka i2 t2) st2.
Proof.
 intros ka st i1 t1 i2 t2 st1 st2 (L & U) O A J P Q R.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct (after_two ka i t st I) as (_ & _ & X & Y & _).
 fold st1 in X. fold st2 in Y. change (length (rsOf st1)=1) in X.
 change (length (rsOf st2)=2) in Y.
 pose proof (window_next _ _ _ _ A ltac:(lia)) as B.
 pose proof (window_next _ _ _ _ B J) as C.
 destruct (window_info _ _ _ _ st K A ltac:(change (1<=17*S (S j));lia)) as (_ & F).
 destruct (window_info _ _ _ _ st1 K B ltac:(lia)) as (_ & F').
 destruct (window_info _ _ _ _ st2 K C ltac:(lia)) as (_ & F'').
 assert (Pos:(0<=a)%Z) by exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (lvk2_K ka K))))) (proj1 (proj2 O))).
 split;[exact (two_funded n y a _ (balanceAt ka i1 t1) L Pos P F)|].
 split;[exact (two_short n y a _ (balanceAt ka i1 t1) U O P F)|].
 exact (tight_price ka (balanceAt ka i t) (balanceAt ka i1 t1) (balanceAt ka i2 t2) st K I
    (proj1 (high_last _ _ _ K P F)) (proj1 (high_last _ _ _ K Q F')) (proj1 (high_last _ _ _ K R F''))).
Qed.
