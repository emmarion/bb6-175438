From BusyCoq Require TM.
From L3 Require Import lin3e221_loop lin3e233_train lin3e233_end lin3e233_pass lin3e232_odd lin3e233_middle lin3e233_word lin3e243_rear lin3e245_fire.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold lin3e194_cut lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e246_phase lin3e246_stop lin3e247_train lin3e213_contact lin3e247_move lin3e247_paid lin3e247_value lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition edge5 q p b r dst l s m G :=
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in let I:=atOdd q s G in
 let st:=lin3e233_end.after3 q p I (paid4 p) in
 let D:=debt5 q p I b in let f:=size5 q p in
 oddHit q j h (shortOdd q s G) /\ lin3e233_middle.middle q I /\
 exists W Z u X,
 let B':=full KE [] W u (N.to_nat Z+(b-paid4 p)) in
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep st W Z /\
 u+clS st W+N.to_nat Z=B-(cellsFN F j+h)+clS (firstOdd q I) X+h+olen1 (lastObj p (paid4 p)) /\
 ready f D B' /\ dst=point f D B' l r.
Theorem train_contact n N k i t m l r a w b tail c :
 let ka:=level n in let q:=fourthSize ka in let p:=span4 n in
 (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 FourthState ka N k i t m l r a w (stoppedOdd q (lin3e243_rear.far3 n b tail) c) ->
 exists dst, c -[tm]->* dst /\
 FourthState ka N k i t m l r a w (edge5 q p b tail dst).
Proof.
 intros ka q p H T.
 destruct (sweep_paid4 n N k i t m l r a w b tail c ltac:(fold p;lia) T)
    as (mid & Run & R).
 assert (Next: exists dst, mid -[tm]->* dst /\
    FourthState ka N k i t m l r a w (edge5 q p b tail dst)).
 { refine (move4 _ _ _ _ _ _ _ _ _ _ (swept4 q p (paid4 p) (rest5 p b tail))
     (edge5 q p b tail) mid _ R).
   intros L s v G _ (Hit & M & W & Z & u & X & A & B & -> & C).
   destruct (contact5 q p _ b W Z u L tail (proj2 (train_scale4 n)) M H B) as (E & D).
   eexists. split;[exact D|]. split;[exact Hit|]. split;[exact M|].
   exists W,Z,u,X. exact (conj A (conj B (conj C (conj E eq_refl)))). }
 destruct Next as (dst & D & E).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run D) E).
Qed.
