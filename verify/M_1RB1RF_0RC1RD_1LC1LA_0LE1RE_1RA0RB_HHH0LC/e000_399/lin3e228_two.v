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
From L3 Require Import lin3e221_loop lin3e221_next lin3e223_cycle lin3e224_class lin3e34_tr lin3e227_relay lin3e8_arith lin3e38_up lin3e228_free lin3e224_margin lin3e11_inv lin3e228_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition twice (f:nat->nat) x := f (f x).
Definition twoTurns ka i t st :=
 advance ka (nextEight i) (twoExtra t) (advance ka i t st).
Definition trainOnly (st:lst) := match st with (_,_,Some _,None)=>True | _=>False end.
Definition bothPresent (st:lst) := match st with (_,_,Some _,Some _)=>True | _=>False end.
Lemma after_two ka i t st : trainOnly st ->
 hasSpace st /\ hasSpace (advance ka i t st) /\
 length (rsOf (advance ka i t st))=length (rsOf st) /\
 length (rsOf (twoTurns ka i t st))=S (length (rsOf st)) /\
 bothPresent (twoTurns ka i t st).
Proof.
 destruct st as [[[rs G] [g|]] [b|]]; intro H;try contradiction.
 unfold twoTurns,advance,putL. cbv zeta.
 split;[exact I|]. split;[exact I|].
 cbn [rsOf fst]. unfold newLv. repeat rewrite trR_length || rewrite map_length || rewrite removelast_length.
 split;[lia|]. split;[lia|exact I].
Qed.
Lemma window_next ka i t j : window ka i t (S j) -> 2<=j ->
 window ka (nextEight i) (twoExtra t) j.
Proof.
 unfold window,nextEight,twoExtra,largeExp,margin,smallIndex. lia.
Qed.
Theorem two_turns n N k i t l Rt st c j :
 let ka:=level n in let st':=twoTurns ka i t st in
 2*twice fourMore k<=N -> window ka i t (S j) -> 2<=j ->
 length (rsOf st)<=17*j -> trainOnly st -> Loop n N k i t l Rt st c ->
 bothPresent st' /\ length (rsOf st')=S (length (rsOf st)) /\
 exists c1 c2,
 c -[tm]->+ c1 /\ c1 -[tm]->+ c2 /\
 Loop n N (fourMore k) (nextEight i) (twoExtra t) l Rt (advance ka i t st) c1 /\
 Loop n N (twice fourMore k) (twice nextEight i) (twice twoExtra t) l Rt st' c2.
Proof.
 intros ka st' J W A L T H.
 destruct (after_two ka i t st T) as (U & V & M & R & B).
 split;[exact B|]. split;[exact R|].
 destruct (loop_step n N k i t l Rt st c (S j)
   ltac:(unfold twice,fourMore in J;unfold fourMore;lia) W ltac:(lia) U H)
  as (mid & c1 & w & _ & P & Q & Y).
 destruct (loop_step n N (fourMore k) (nextEight i) (twoExtra t) l Rt (advance ka i t st)
   c1 j J (window_next _ _ _ _ W A) ltac:(rewrite M;exact L) V Y)
  as (last & c2 & v & _ & P' & Q' & Z0).
 exists c1,c2. exact (conj (progress_trans _ _ _ _ P Q)
   (conj (progress_trans _ _ _ _ P' Q') (conj Y Z0))).
Qed.
