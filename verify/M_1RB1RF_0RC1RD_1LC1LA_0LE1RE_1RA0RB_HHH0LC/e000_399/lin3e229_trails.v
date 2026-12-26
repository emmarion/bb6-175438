From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e223_cycle lin3e227_relay lin3e228_capacity lin3e38_up lin3e228_free lin3e228_loop lin3e228_two lin3e229_window lin3e229_facts lin3e229_test.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma two_price ka k r s u st : 3<=ka -> lifts ka k -> trainOnly st ->
 let st1:=putL ka r st in let st2:=putL ka s st1 in
 let b:=highLast ka r st in let c:=highLast ka s st1 in let d:=highLast ka u st2 in
 boundedU ka b -> boundedU ka c -> boundedU ka d -> (b<=d)%Z ->
 passesU ka k u st2.
Proof.
 destruct st as [[[rs G] [g|]] [a|]]; intros K W T;try contradiction.
 intros st1 st2 b c d B C D L.
 exact (testU ka k b c d _ K W B C D L
    (priced_gap _ _ _ K (proj1 (proj2 B)) (proj1 (proj2 C)))).
Qed.
Lemma window_info ka i t j st : 3<=ka -> window ka i t j -> length (rsOf st)<=17*j ->
 gates ka i t /\ fits ka (balanceAt ka i t) st.
Proof.
 intros K W H. pose proof (window_checks _ _ _ _ K W) as C.
 split;[|exact (capacity_guard _ _ _ _ _ K H C)].
 specialize (C 0 (Nat.le_0_l j)). rewrite !Nat.add_0_r in C. exact (proj1 C).
Qed.
Theorem three_trails ka k i t j st :
 3<=ka -> lifts ka k -> trainOnly st -> window ka i t (S (S j)) ->
 2<=j -> S (length (rsOf st))<=17*j ->
 let i1:=nextEight i in let t1:=twoExtra t in
 let i2:=nextEight i1 in let t2:=twoExtra t1 in
 let st1:=advance ka i t st in let st2:=twoTurns ka i t st in
 Aligned ka i t st -> Aligned ka i1 t1 st1 -> Aligned ka i2 t2 st2 ->
 passesU ka k (balanceAt ka i2 t2) st2 /\ fits ka (balanceAt ka i2 t2) st2.
Proof.
 intros K W T A J L i1 t1 i2 t2 st1 st2 P Q R.
 destruct (after_two ka i t st T) as (_ & _ & X & Y & _).
 fold st1 in X. fold st2 in Y.
 pose proof (window_next _ _ _ _ A ltac:(lia)) as B.
 pose proof (window_next _ _ _ _ B J) as C.
 destruct (window_info _ _ _ _ st K A ltac:(lia)) as (G & F).
 destruct (window_info _ _ _ _ st1 K B ltac:(lia)) as (G' & F').
 destruct (window_info _ _ _ _ st2 K C ltac:(lia)) as (_ & F'').
 split;[|exact F''].
 exact (two_price ka k (balanceAt ka i t) (balanceAt ka i1 t1) (balanceAt ka i2 t2) st K W T
  (proj1 (high_last _ _ _ K P F)) (proj1 (high_last _ _ _ K Q F')) (proj1 (high_last _ _ _ K R F''))
  (Z.le_trans _ _ _ (risingU _ _ _ _ _ K P F Q F' (next_value _ _ _ K G) (or_introl X))
    (risingU _ _ _ _ _ K Q F' R F'' (next_value _ _ _ K G') (or_intror (eq_trans Y (f_equal S (eq_sym X))))))).
Qed.
