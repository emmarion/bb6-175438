From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e292_even lin3e107_cfold lin3e107_frzv lin3e126_frz2 lin3e133_frzb lin3e233_middle lin3e233_word lin3e292_space lin3e51_wakef lin3e82_word lin3e93_frz lin3e292_odd lin3e107_frzt lin3e131_frzt1 lin3e98_frz0 lin3e628_space.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_even_contact q p I g : wide_separation q p -> lin3e233_middle.middle q I ->
 Nat.even (bres I)=true ->
 forall W G, Rep (firstOdd q I) W G -> forall l n r, exists W' G' n',
 Rep (even_wake q p I) W' G' /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> fzB (S p) ([S0]^^((pad p)+g) *> r)) -[tm]->*
 cfgS (even_wake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS (even_wake q p I) W'+N.to_nat G'+length (fbL p g)=
 n+clS (firstOdd q I) W+N.to_nat G+length (fzBL (S p) ((pad p)+g)).
Proof.
 intros A M C W G R.
 destruct (wide_fuel_bounds _ _ _ A M) as (U & V & D & B & J).
 destruct (landingC K1 [0] q I W G R ltac:(unfold lval;change (hv [0]) with 0%Z;lia))
   as (X & Ne & L & E & H & T).
 unfold lval in H. change (hv [0]) with 0%Z in H.
 destruct (bres_spec I) as (_ & _ & Lim).
 assert (Cases:bres I=0 \/ bres I=2) by
   (destruct (bres I) as [|[|[|[|i]]]];cbn in C;try discriminate;lia).
 destruct A as [P Q].
 destruct (even_space p P) as (Y & EY & F & N0).
 assert (EZ:forall x, fzB (S p) x=lin3e107_frzv.fzV Y x) by (intro x;unfold fzB,lin3e107_frzv.fzV;rewrite F;reflexivity).
 apply (fin_stepC K1 [0] I W G KE [0] (S q) (4*I+2)%Z (6*Lp p-3) (fuel q) X
  (fun r=>fzB (S p) ([S0]^^((pad p)+g) *> r)) (fbehind p g)
  (fzBL (S p) ((pad p)+g)) (fbL p g) (fzB_L _ _) (fbehind_L _ _) T ltac:(lia)).
 unfold fuel in *. rewrite p4_eq in *.
 destruct Cases as [C0|C0];rewrite C0 in E,H |- *.
 - destruct (frozen_t1_g0_law_hd p Y ltac:(lia) EY (pad p) g N0 0 X ltac:(lia) Ne ltac:(lia)
    ltac:(rewrite L;lia) ltac:(rewrite L;lia))
    as (h & Z & m & c & Bh & _ok & Id & Len & Eq & Cost & Run).
   rewrite L in Len,Cost.
   assert (h=0). { apply (proj1 (head_of Z h _ _ok Id Bh eq_refl)). lia. } subst h.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   intros l n r. cbv beta. rewrite EZ. exact (Run l n r).
 - destruct (frozen_t1_g2_law_hd p Y ltac:(lia) EY (pad p) g N0 0 X ltac:(lia) Ne ltac:(lia)
    ltac:(rewrite L;lia) ltac:(rewrite L;lia))
    as (h & Z & m & c & Bh & _ok & Id & Len & Eq & Cost & Run).
   rewrite L in Len,Cost.
   assert (h=0). { apply (proj1 (head_of Z h _ _ok Id Bh eq_refl)). lia. } subst h.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   intros l n r. cbv beta. rewrite EZ. exact (Run l n r).
Qed.
Theorem wide_odd_contact q p I g : wide_separation q p -> lin3e233_middle.middle q I ->
 Nat.even (bres I)=false ->
 forall W G, Rep (firstOdd q I) W G -> forall l n r, exists W' G' n',
 Rep (odd_wake q p I) W' G' /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> fzB (S p) ([S0]^^((Nfz (S p))+g) *> r)) -[tm]->*
 cfgS (odd_wake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind (S p) g r) /\
 n'+clS (odd_wake q p I) W'+N.to_nat G'+length (fbL (S p) g)=
 n+clS (firstOdd q I) W+N.to_nat G+length (fzBL (S p) ((Nfz (S p))+g)).
Proof.
 intros A M C W G R.
 destruct (wide_fuel_bounds _ _ _ A M) as (U & V & D & B & J).
 destruct (landingC K1 [0] q I W G R ltac:(unfold lval;change (hv [0]) with 0%Z;lia))
   as (X & Ne & L & E & H & T).
 unfold lval in H. change (hv [0]) with 0%Z in H.
 destruct (bres_spec I) as (_ & _ & Lim).
 assert (Cases:bres I=1 \/ bres I=3) by
   (destruct (bres I) as [|[|[|[|i]]]];cbn in C;try discriminate;lia).
 destruct A as [P Q].
 apply (fin_stepC K1 [0] I W G K1 [] (S q) (-2*I-34+8*p4 q)%Z (6*Lp (S p)-6) (light q) X
  (fun r=>fzB (S p) ([S0]^^((Nfz (S p))+g) *> r)) (fbehind (S p) g)
  (fzBL (S p) ((Nfz (S p))+g)) (fbL (S p) g) (fzB_L _ _) (fbehind_L _ _) T ltac:(lia)).
 unfold light in *. rewrite p4_eq in *.
 destruct Cases as [C0|C0];rewrite C0 in E,H |- *.
 - destruct (frozen_t1_g1_law_hd (S p) ltac:(lia) (Nfz (S p)) g (frz_room0 _) 0 X ltac:(lia) ltac:(lia)
    ltac:(rewrite L;lia) ltac:(rewrite L;lia))
    as (Z & m & c & _ok & Id & Len & Eq & Cost & Run).
   rewrite ?L in Len,Cost,Eq.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
 - destruct (frozen_t1_g3_law_hd (S p) ltac:(lia) (Nfz (S p)) g (frz_room0 _) 0 X ltac:(lia) ltac:(lia)
    ltac:(rewrite L;lia) ltac:(rewrite L;lia))
    as (Z & m & c & _ok & Id & Len & Eq & Cost & Run).
   rewrite ?L in Len,Cost,Eq.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
Qed.
