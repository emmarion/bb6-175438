From BusyCoq Require TM.
From L3 Require lin3e36_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e228_free.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_cycle lin3e228_loop lin3e243_affine lin3e229_window lin3e245_window lin3e38_up lin3e251_loaded lin3e251_loop lin3e254_affine lin3e253_space lin3e253_merge lin3e253_link lin3e254_series lin3e254_cap lin3e254_move.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Stack4 n N k i t m l Rt r h u rs y v H b st c :=
 let ka:=level n in let w:=shift4 ka b v in
 series4 ka v H /\ aligned4 ka w st /\ Linked4 n N k i t m l Rt r h u rs y w st c.
Theorem stack4_step n N k i t m l Rt r h u rs y v H b st c j w w' :
 let ka:=level n in let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in let st':=advance4 ka (shift4 ka b v) st in
 lin3e36_res.i0K ka+3<=2*k -> i+16=2*k+1 ->
 lifts ka w -> lifts3 ka w' -> 2*sixteen fourMore k<=N ->
 window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 5+length rs+u<=h -> S b<=H -> length (rsOf st)+b<=H -> hasSpace st ->
 Stack4 n N k i t m l Rt r h u rs y v H b st c ->
 length xs=2+length rs /\
 exists a dst, c -[tm]->+ dst /\
 Stack4 n N (sixteen fourMore k) (sixteen nextEight i) (sixteen twoExtra t)
  (8+m) l Rt r h (4+u) xs a v H (S b) st' dst.
Proof.
 intros ka z d xs st' E Q W W' J V A L D U F Free (S0 & Al & Link).
 destruct (next_zone4 ka v H b st ltac:(unfold ka,level;lia) S0 U F Al Free)
   as (Al' & Act).
 destruct (linked_step4 n N k i t m l Rt r h u rs y (shift4 ka b v) st c j w w' st'
   E Q W W' J V A L D Act (proj1 Al') Link)
   as (Len & a & dst & Run & Next).
 split;[exact Len|]. exists a,dst. exact (conj Run (conj S0 (conj Al' Next))).
Qed.
Definition frozen4 ka v g := advance4 ka v (waiting4 ka g).
Definition full4 ka v g := advance4 ka (shift4 ka 1 v) (frozen4 ka v g).
Lemma frozen_shape ka v g :
 rsOf (frozen4 ka v g)=[] /\ hasSpace (frozen4 ka v g).
Proof. split;[reflexivity|exact I]. Qed.
Lemma full_shape ka v g :
 length (rsOf (full4 ka v g))=1 /\ ~hasSpace (full4 ka v g).
Proof. split;[reflexivity|exact (fun H=>H)]. Qed.
