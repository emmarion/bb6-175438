From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e107_cfold lin3e107_frzv lin3e233_word lin3e233_middle.
Import ListNotations.
From L3 Require Import lin3e292_room lin3e292_space lin3e292_even lin3e133_vlife lin3e133_vcell lin3e133_foldv lin3b1_jump lin3e107_cons lin3s3_vdesc lin3e52_even lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition vPairL p Y x : list sym :=
 [S1]^^7 ++ flat (T1::T0::T1::Y) ++ tc (vT2 p) ++ [S0]^^x.
Lemma vPair_L p Y x r : fzW2 p Y ([S0]^^x *> r) = vPairL p Y x *> r.
Proof. unfold fzW2,lin3e107_frzv.fzV,vPairL. rewrite rs_flat,!Str_app_assoc. reflexivity. Qed.
Lemma vPair_len p Y g : 2<=p -> Tp::T1::Y=XV p (2*Lp p-2) ->
 length (vPairL p Y (NV2 p+g))=8*Lp p+4*p+18+g.
Proof.
 intros P H. unfold vPairL. rewrite !length_app,!len_p1,flat_len.
 pose proof (NV2_closed p P) as E. unfold clV,vT2 in *. rewrite <-H in E.
 unfold tlen in E. cbn [rl rtl] in *. lia.
Qed.
Theorem even_contactV q p I g : separation q p -> lin3e233_middle.middle q I ->
 Nat.even (bres I)=true ->
 forall W G, Rep (firstOdd q I) W G -> forall l n r, exists W' G' n',
 Rep (even_wake q p I) W' G' /\
 cfgS (firstOdd q I) W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) ([S0]^^((NV2 p)+g) *> r)) -[tm]->*
 cfgS (even_wake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS (even_wake q p I) W'+N.to_nat G'+length (fbVL p g)=
 n+clS (firstOdd q I) W+N.to_nat G+(8*Lp p+4*p+18+g).
Proof.
 intros A M C W G R.
 destruct (fuel_bounds _ _ _ A M) as (U & V & D & B & J).
 destruct (landingC K1 [0] q I W G R ltac:(unfold lval;change (hv [0]) with 0%Z;lia))
   as (X & Ne & L & E & H & T).
 unfold lval in H. change (hv [0]) with 0%Z in H.
 destruct (bres_spec I) as (_ & _ & Lim).
 assert (Cases:bres I=0 \/ bres I=2) by
   (destruct (bres I) as [|[|[|[|i]]]];cbn in C;try discriminate;lia).
 destruct A as [P Q].
 destruct (fzV_fzW2 p ltac:(lia)) as (Y & EY & EZ).
 intros l n r. rewrite EZ,<-(vPair_len p Y g ltac:(lia) EY).
 refine (fin_stepC K1 [0] I W G KE [0] (S q) (4*I+2)%Z (6*Lp p-3) (fuel q) X
  (fun r=>fzW2 p Y ([S0]^^((NV2 p)+g) *> r)) (fbehindV p g)
  (vPairL p Y ((NV2 p)+g)) (fbVL p g) (vPair_L _ _ _) (fbehindV_L _ _) T ltac:(lia) _ l n r).
 unfold fuel in *. rewrite p4_eq in *.
 destruct Cases as [C0|C0];rewrite C0 in E,H |- *.
 - destruct (vword_t1_g0_law_hd p Y ltac:(lia) EY g 0 X ltac:(lia) Ne ltac:(lia)
    ltac:(rewrite L;lia) ltac:(rewrite L;lia))
    as (h & Z & m & c & Bh & _ok & Id & Len & Eq & Cost & Run).
   rewrite L in Len,Cost.
   assert (h=0). { apply (proj1 (head_of Z h _ _ok Id Bh eq_refl)). lia. } subst h.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
 - destruct (vword_t1_g2_law_hd p Y ltac:(lia) EY g 0 X ltac:(lia) Ne ltac:(lia)
    ltac:(rewrite L;lia) ltac:(rewrite L;lia))
    as (h & Z & m & c & Bh & _ok & Id & Len & Eq & Cost & Run).
   rewrite L in Len,Cost.
   assert (h=0). { apply (proj1 (head_of Z h _ _ok Id Bh eq_refl)). lia. } subst h.
   exists Z,m,c. split;[intro X0;rewrite X0 in Len;cbn in Len;lia|].
   split;[exact Len|]. split;[reflexivity|]. split;[lia|]. split;[exact Cost|].
   exact Run.
Qed.
