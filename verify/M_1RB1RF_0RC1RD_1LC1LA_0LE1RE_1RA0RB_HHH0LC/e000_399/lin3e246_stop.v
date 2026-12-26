From BusyCoq Require TM.
From L3 Require Import lin3e227_relay lin3e228_loop lin3e236_fresh lin3e236_turns lin3e239_band lin3e241_size lin3e221_loop.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e245_fire lin3e243_affine lin3e243_place lin3e244_five lin3e245_path lin3e246_short lin3e245_guard lin3e245_window lin3e229_test lin3e237_affine.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e223_cycle lin3e246_phase lin3e229_window lin3e243_cycle lin3e243_range lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition FourthState ka N k i t m l r a w stage :=
 exists rs y,
 let st:=triple ka i t rs y in
 length rs=m /\ rs<>[] /\ ready4 ka i t rs y /\
 synced ka (last rs 0%Z) (Z.of_nat (y-2)) /\
 passesU ka w (balanceAt ka (thrice nextEight i) (thrice twoExtra t)) st /\
 FourthPhase ka N k i t l rs y (shift3 ka 4 r) (both3 ka r a) a stage.
Theorem climb_contact n N k i t m l Rt r h a c j w w' :
 let ka:=level n in
 lifts ka w -> lifts3 ka w' -> 2*thrice fourMore (twelve fourMore k)<=N ->
 lin3e228_loop.window ka i t (15+j) -> 2<=j -> 8+m<=17*j ->
 6<=h -> series3 ka r h -> (p4 (odd4 n)<=Z.of_nat a<=10*p4 (odd4 n))%Z ->
 ThirdLoop n N k i t m l Rt (shift3 ka 1 r) (zone3 ka (freshL [] a)) c ->
 exists dst, c -[tm]->+ dst /\
 FourthState ka N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t)
   (6+m) l r a w (stoppedOdd (fourthSize ka) (den Rt 0inf) dst).
Proof.
 intros ka W W' J V A L D F (Y & U) H.
 destruct (rise_path n N k i t m l Rt r h a c j w w' W W' J V A L D F Y H)
   as (mid & P & rs & y & Len & Ne & Ready & Sync & Test & Meet).
 set (b:=shift3 ka 1 r).
 pose proof (F 1 ltac:(lia)) as B. fold b in B.
 pose proof (proj2 (initial_front n b a 0%N Y B)) as S0a.
 destruct (seed3 ka r h a ltac:(lia) F S0a) as (_ & _ & Al).
 destruct (short_guards n r h 2 b a D F B U Al) as (Narrow & Short).
 pose proof (proj1 (front_guards n r h 2 b a w' D F W' (proj1 (allows_range _ _ B)) Y Al)) as Pass.
 destruct (fourth_stop ka N (twelve fourMore k) (twelve nextEight i) (twelve twoExtra t) l
    Rt rs y (shift3 ka 4 r) (both3 ka r a) a w' mid ltac:(unfold ka,level;lia)
    Pass Narrow Short Meet) as (dst & Q & R).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ P Q)|].
 exists rs,y. exact (conj Len (conj Ne (conj Ready (conj Sync (conj Test R))))).
Qed.
