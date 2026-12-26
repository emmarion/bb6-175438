From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e20_zone lin3e36_resK lin3e83_law lin3e92_inv lin3e35_wok lin3e221_place lin3e221_full lin3e221_loop lin3e221_next lin3e223_place lin3e223_cycle lin3e224_class lin3e227_relay lin3e227_upper lin3e228_capacity lin3e38_up lin3e228_free lin3e224_margin.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition window ka i t j :=
 largeExp ka i t /\ 2<=j /\ margin ka (i+8*j) (t+2*j).
Lemma window_checks ka i t j : 3<=ka -> window ka i t j ->
 forall a, a<=j -> checkAt ka (i+8*a) (t+2*a).
Proof.
 intros K (E & J & B) a A.
 set (u:=i+8*a). set (v:=t+2*a).
 assert (D:largeExp ka u v) by (unfold largeExp,u,v in *;lia).
 assert (M:margin ka u v) by (unfold margin,smallIndex,u,v in *;lia).
 split;[|exact (conj M D)].
 assert (T:forall x y, 4*u+8*y<=4*x+8*v -> x<=u+6 -> y<=v+2 -> mergeOK ka x y).
 { intros x y L X Y. apply regular_index;[exact K| |].
   - unfold valOKh,hK. unfold largeExp in D. destruct (Nat.odd ka);lia.
   - unfold smallIndex. unfold margin,smallIndex in M. lia. }
 split;[apply T;lia|]. split;[apply T;lia|].
 split;[exact (proj1 (T (u+4) (S v) ltac:(lia) ltac:(lia) ltac:(lia)))|apply T;lia].
Qed.
Lemma window_fits ka k i t j : i0K ka+3<=2*k -> i+16=2*k+1 ->
 window ka i t j -> fitsK ka (basePair ka k+10).
Proof.
 intros I H (_ & J & B). unfold fitsK,basePair,PbK.
 unfold margin,smallIndex,pK in B. lia.
Qed.
Definition Loop n N k i t l Rt st c :=
 let ka:=level n in
 Aligned ka i t st /\ Relay n N k i t l (denZ (upperP ka) (zone ka st) Rt) c.
Theorem loop_step n N k i t l Rt st c j :
 let ka:=level n in let st':=advance ka i t st in
 2*fourMore k<=N -> window ka i t j -> length (rsOf st)<=17*j ->
 hasSpace st -> Loop n N k i t l Rt st c ->
 exists mid dst w,
 PairInv n N (S k) (S (twoExtra (twoExtra t))) (Placed w) l
   (denZ (upperP ka) (zone ka st') Rt) mid /\
 c -[tm]->+ mid /\ mid -[tm]->+ dst /\
 Loop n N (fourMore k) (nextEight i) (twoExtra t) l Rt st' dst.
Proof.
 intros ka st' J W L B (A & R).
 assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (window_checks _ _ _ _ K W) as H.
 pose proof (window_fits _ _ _ _ _ (proj1 R) (proj1 (proj2 (proj2 R))) W) as F.
 assert (T:checkAt ka (nextEight i) (twoExtra t)).
 { unfold nextEight,twoExtra. replace (S (S t)) with (t+2*1) by lia.
   exact (H 1 ltac:(destruct W as (_ & X & _);lia)). }
 destruct (upper_free ka i t st j K A B L H T) as (U & X).
 assert (M:gates ka (nextEight (nextEight i)) (twoExtra (twoExtra t))).
 { replace (nextEight (nextEight i)) with (i+8*2) by (unfold nextEight;lia).
   replace (twoExtra (twoExtra t)) with (t+2*2) by (unfold twoExtra;lia).
   exact (proj1 (H 2 (proj1 (proj2 W)))). }
 destruct (relay_step n N k i t _ l _ _ Rt c J F (le_n _) M X R)
   as (mid & dst & w & P & Y & Z0 & V).
 exists mid,dst,w. exact (conj P (conj Y (conj Z0 (conj U V)))).
Qed.
