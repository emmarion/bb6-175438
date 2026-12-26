From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e107_cfold lin3e233_word lin3e233_middle.
Import ListNotations.
From L3 Require Import lin3e292_room lin3e292_space lin3e292_odd lin3e133_vlife lin3e133_vcell lin3e133_foldv lin3e52_even lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem odd_contactV q p I g : separation q p -> lin3e233_middle.middle q I ->
 Nat.even (bres I)=false ->
 forall W G, Rep (firstOdd q I) W G -> forall l n r, exists W' G' n',
 Rep (odd_wake q p I) W' G' /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) ([S0]^^((NV (S p))+g) *> r)) -[tm]->*
 cfgS (odd_wake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehindV (S p) g r) /\
 n'+clS (odd_wake q p I) W'+N.to_nat G'+length (fbVL (S p) g)=
 n+clS (firstOdd q I) W+N.to_nat G+(8*Lp (S p)+4*S p+14+g).
Proof.
 intros A M C W G R.
 destruct (fuel_bounds _ _ _ A M) as (U & V & D & B & J).
 destruct (landingC K1 [0] q I W G R ltac:(unfold lval;change (hv [0]) with 0%Z;lia))
   as (X & Ne & L & E & H & T).
 unfold lval in H. change (hv [0]) with 0%Z in H.
 destruct (bres_spec I) as (_ & _ & Lim).
 assert (Cases:bres I=1 \/ bres I=3) by
   (destruct (bres I) as [|[|[|[|i]]]];cbn in C;try discriminate;lia).
 destruct A as [P Q].
 destruct (fzV_fzW (S p) ltac:(lia)) as (Y & EY & EZ).
 intros l n r. rewrite EZ,<-(fzWL_len (S p) Y ltac:(lia) EY g).
 refine (fin_stepC K1 [0] I W G K1 [] (S q) (-2*I-34+8*p4 q)%Z (6*Lp (S p)-6) (light q) X
  (fun r=>fzW (S p) Y ([S0]^^((NV (S p))+g) *> r)) (fbehindV (S p) g)
  (fzWL (S p) Y ((NV (S p))+g)) (fbVL (S p) g) (fzW_L _ _ _) (fbehindV_L _ _) T ltac:(lia) _ l n r).
 unfold light in *. rewrite p4_eq in *.
 destruct Cases as [C0|C0];rewrite C0 in E,H |- *.
 - destruct (vword_t1_g1_law_hd (S p) Y ltac:(lia) EY g 0 X ltac:(lia) ltac:(lia)
    ltac:(rewrite L;lia) ltac:(rewrite L;lia))
    as (Z & m & c & _ok & Id & Len & Eq & Cost & Run).
   rewrite ?L in Len,Cost,Eq.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
 - destruct (vword_t1_g3_law_hd (S p) Y ltac:(lia) EY g 0 X ltac:(lia) ltac:(lia)
    ltac:(rewrite L;lia) ltac:(rewrite L;lia))
    as (Z & m & c & _ok & Id & Len & Eq & Cost & Run).
   rewrite ?L in Len,Cost,Eq.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
Qed.
