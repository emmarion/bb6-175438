From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any lin3e51_wakef lin3e82_word lin3e93_frz lin3e98_frz0 lin3e133_frzb lin3e107_cfold lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition head_cost q := 4*(mf q+1)+12*q+12.
Definition head_value q I := (-2*I-4+8*p4 q)%Z.
Lemma head_cases p N g h X I :
 1<=p -> N+rl (Tp::T1::fzr p)=8*Lp p+4*p+12 ->
 let q:=length X in
 h<=1 -> (8<=Ew X)%Z -> (Eh [h] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (head_cost q)+4<=8*p4 q*(Z.of_nat h+1))%Z ->
 head_cost q<=6*Lp p ->
 exists Z k c, Z<>[] /\ length Z=S q /\ hok []=true /\
 (Eh [] Z+Z.of_nat c=head_value q I)%Z /\ c<=head_cost q /\
 forall l n r, cfgK KE [h] X l n ([S0]^^(bres I) *> fzB p ([S0]^^(N+g) *> r)) -[tm]->*
 cfgK KE [] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehind p g r).
Proof.
 intros P E q Hh H V U R.
 unfold head_cost,head_value,q in *. rewrite p4_eq in U |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (frozen_tE_g0_law_hd p P N g E h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   intros. apply progress_evstep. apply Run.
 - destruct (frozen_tE_g1_law_hd p P N g E h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (frozen_tE_g2_law_hd p P N g E h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (frozen_tE_g3_law_hd p P N g E h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
Qed.
Definition woke q p I := (KE,[],S q,(head_value q I-Z.of_nat (6*Lp p))%Z):sst.
Theorem counted_head q p I h g :
 1<=p -> h<=1 -> (8<=lval [h] q I)%Z ->
 (2*lval [h] q I+Z.of_nat (head_cost q)+4<=8*p4 q*(Z.of_nat h+1))%Z ->
 head_cost q<=6*Lp p ->
 forall W G, Rep (KE,[h],q,I) W G -> forall l n r,
 exists W' G' n', Rep (woke q p I) W' G' /\
 cfgS (KE,[h],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS (woke q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS (woke q p I) W'+N.to_nat G'+length (fbL p g)=
 n+clS (KE,[h],q,I) W+N.to_nat G+length (fzBL p (Nfz p+g)).
Proof.
 intros P Hh H U R W G T.
 destruct (landingC KE [h] q I W G T ltac:(lia)) as (X & _ & L & V & E & Run).
 eapply (fin_stepC KE [h] I W G KE [] (S q) (head_value q I) (6*Lp p) (head_cost q)
    X (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (fbehind p g)
    (fzBL p (Nfz p+g)) (fbL p g) (fzB_L p _) (fbehind_L p g) Run R).
 pose proof (head_cases p _ g h X I P (frz_room0 p)) as A. cbv zeta in A.
 rewrite L in A. apply A;try assumption;lia.
Qed.
