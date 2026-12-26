From BusyCoq Require TM.
From L3 Require lin3e52_even.
From L3 Require Import lin3e221_loop lin3e233_train lin3e233_end lin3e233_pass lin3e232_odd lin3e233_middle lin3e233_word lin3e245_fire.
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
From L3 Require Import lin3e246_stop lin3e247_train lin3e213_contact lin3e247_move lin3e247_paid lin3e247_contact lin3e249_guard lin3e249_room lin3e249_fall lin3e247_value lin3e93_sweep.
Local Open Scope nat_scope.
Definition sent5 q p b v dst l s m G :=
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in let j:=stopAt F U in let h:=remGap F U in
 let B:=mass F s (N.to_nat m) (N.to_nat G) in let I:=atOdd q s G in
 let st:=lin3e233_end.after3 q p I (paid4 p) in
 let D:=debt5 q p I b in let f:=size5 q p in
 oddHit q j h (shortOdd q s G) /\ lin3e233_middle.middle q I /\
 exists W Z u X,
 let B':=full KE [] W u (N.to_nat Z+(b-paid4 p)) in
 Rep (firstOdd q I) X (N.of_nat h) /\ Rep st W Z /\
 u+clS st W+N.to_nat Z=B-(cellsFN F j+h)+clS (firstOdd q I) X+h+olen1 (lastObj p (paid4 p)) /\
 ready f D B' /\ exists a, (2<=a)%N /\ Z.of_N a=token5 f v D B' /\
 dst=overflow5 l (final5 (v+f)) a.
Theorem send5 n N k i t m l r a w b v c :
 let ka:=level n in let q:=fourthSize ka in let p:=span4 n in
 scales5 (size5 q p) v -> (Z.of_nat b<=p4 (z3 q p))%Z ->
 FourthState ka N k i t m l r a w (edge5 q p b (lin3e52_even.fzV (S v) 0inf) c) ->
 exists dst, c -[tm]->* dst /\ FourthState ka N k i t m l r a w (sent5 q p b v dst).
Proof.
 intros ka q p H G T.
 refine (move4 _ _ _ _ _ _ _ _ _ _ (edge5 q p b (lin3e52_even.fzV (S v) 0inf))
    (sent5 q p b v) c _ T).
 intros L s m' g _ (Hit & M & W & Z & u & X & R & P & C & A & ->).
 assert (B:within5 (size5 q p) (value (size5 q p) (debt5 q p (atOdd q s g) b))).
 { unfold value,debt5. rewrite Z.sub_add. exact (signal_band q p _ b (proj2 (train_scale4 n)) M G). }
 destruct (overflowV _ _ _ _ L H B A) as (a' & U & V & Run).
 eexists. split;[exact (progress_evstep _ _ _ Run)|].
 split;[exact Hit|]. split;[exact M|]. exists W,Z,u,X.
 split;[exact R|]. split;[exact P|]. split;[exact C|]. split;[exact A|].
 exists a'. exact (conj U (conj V eq_refl)).
Qed.
