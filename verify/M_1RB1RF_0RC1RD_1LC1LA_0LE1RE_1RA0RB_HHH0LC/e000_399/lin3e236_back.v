From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e20_zone lin3e20_asc lin3e9_unit lin3e221_loop lin3e223_place lin3e223_cycle lin3e224_cross lin3e227_relay lin3e38_up lin3e228_free lin3e228_loop lin3e229_facts lin3e230_cost lin3e230_fire lin3e235_gaps lin3e235_link lin3e236_fresh lin3e236_measure lin3e236_deposit lin3e236_stack lin3e236_place lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition stored3 ka h Rt :=
 runsZ (front3 ka) [([(ret3 ka-2)%N],Some (N.of_nat h),None)] Rt.
Definition issued ka i t st a h :=
 exists g gf rho m s inc,
 st=(rsOf st,bigSix ka,Some g,Some gf) /\
 measured ka (highLast ka (balanceAt ka i t) st) g rho m s inc /\
 a=deposit s m inc /\
 (Z.of_nat h=thirdGap (upperP ka) gf-upperCost (front3 ka) s)%Z.
Theorem placed_resume n N k i t l Rt st z c j :
 let ka:=level n in let d:=balanceAt ka i t in
 i0K ka+3<=2*k -> i+16=2*k+1 -> 2*fourMore k<=N ->
 window ka i t j -> Aligned ka i t st -> fits ka d st ->
 placed3 ka N k i t l Rt st z c ->
 exists a h, (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 (p4 z<=3*Z.of_nat h)%Z /\ issued ka i t st a h /\ resumed n N k i t l (stored3 ka h Rt) st a c.
Proof.
 intros ka d I E J W A F (g & gf & u & x & Bs & rho & m & s & inc & h &
   St & C & L & T & Fire & B & P & G & Eq & ->).
 set (a:=deposit s m inc) in *.
 assert (U:ge2 [a]) by (constructor;[unfold a,deposit,bigToken;lia|constructor]).
 assert (R:(2<=ret3 ka)%N) by (unfold ret3;lia).
 exists a,h. split;[exact B|]. split;[exact G|].
 split.
 - exists g. exists gf,rho,m. exists s. exists inc. exact (conj St (conj Fire (conj eq_refl Eq))).
 - exact (stacked_loop n N k i t l st u x Bs a (stored3 ka h Rt) j [a] (ret3 ka)
    (out3 ka h Rt) I E J W A F C L T U R eq_refl P).
Qed.
Definition rebuilt ka d st := removelast (newLv (KR (upperP ka)) d (rsOf st)).
Lemma as_fresh ka d st a :
 refresh ka d (rsOf st) a=freshL (rebuilt ka d st) (N.to_nat a).
Proof.
 unfold refresh, freshL, rebuilt.
 replace (N.of_nat (N.to_nat a-2)) with (a-2)%N by lia. reflexivity.
Qed.
