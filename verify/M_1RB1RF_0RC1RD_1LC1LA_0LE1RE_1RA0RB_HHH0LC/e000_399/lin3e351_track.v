From BusyCoq Require TM.
From L3 Require lin3e52_even.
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
From L3 Require Import lin3e246_phase lin3e246_stop lin3e247_train lin3e213_contact lin3e247_move lin3e247_paid lin3e249_guard lin3e249_room lin3e249_fall lin3e247_value lin3e351_transfer lin3e93_sweep.
Local Open Scope nat_scope.
Definition tracked5 q p b v dst l s m G :=
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in let I:=atOdd q s G in
 let st:=lin3e233_end.after3 q p I (paid4 p) in
 let D:=debt5 q p I b in let f:=size5 q p in
 oddHit q j h (shortOdd q s G) /\ lin3e233_middle.middle q I /\
 exists W Z u X,
 let B':=full KE [] W u (N.to_nat Z+(b-paid4 p)) in
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep st W Z /\
 u+clS st W+N.to_nat Z=B-(cellsFN F j+h)+clS (firstOdd q I) X+h+olen1 (lastObj p (paid4 p)) /\
 B'=B+olen1 (lastObj p b) /\ ready f D B' /\ exists a, (2<=a)%N /\ Z.of_N a=token5 f v D B' /\
 dst=overflow5 l (final5 (v+f)) a.
Theorem track5 n N k i t m l r a w b v c :
 let ka:=level n in let q:=fourthSize ka in let p:=span4 n in
 scales5 (size5 q p) v -> (2*p4 p<=Z.of_nat b<=p4 (z3 q p))%Z ->
 FourthState ka N k i t m l r a w
   (stoppedOdd q (lin3e243_rear.far3 n b (lin3e52_even.fzV (S v) 0inf)) c) ->
 exists dst, c -[tm]->* dst /\ FourthState ka N k i t m l r a w (tracked5 q p b v dst).
Proof.
 intros ka q p K T H.
 refine (move4 _ _ _ _ _ _ _ _ _ _ (stoppedOdd q _) (tracked5 q p b v) c _ H).
 intros L s m0 G S0a (Hit & M & ->).
 destruct (transfer n q s G (N.to_nat m0) b L (lin3e52_even.fzV (S v) 0inf)
   (proj2 (train_scale4 n)) M Hit S0a T) as (W & Z & u & X & RX & R & C & E & Run).
 destruct (contact5 q p _ b W Z u L (lin3e52_even.fzV (S v) 0inf)
    (proj2 (train_scale4 n)) M T R) as (Ready & Step).
 assert (Band:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s G) b))).
 { unfold value,debt5. rewrite Z.sub_add.
   exact (signal_band q p _ b (proj2 (train_scale4 n)) M (proj2 T)). }
 destruct (overflowV _ _ _ _ L K Band Ready) as (a' & Ge & Eq & End).
 eexists. split.
 - exact (evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ Step (progress_evstep _ _ _ End))).
 - split;[exact Hit|]. split;[exact M|]. exists W,Z,u,X.
   split;[exact RX|]. split;[exact R|]. split;[exact C|]. split;[exact E|]. split;[exact Ready|].
   exists a'. exact (conj Ge (conj Eq eq_refl)).
Qed.
