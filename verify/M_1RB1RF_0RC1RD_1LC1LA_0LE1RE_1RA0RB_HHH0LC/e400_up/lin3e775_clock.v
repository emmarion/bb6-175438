From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e35_cst lin3e775_drop lin3e775_base lin3e775_mark.
Local Open Scope Z_scope.
Fixpoint seek (n:nat) (T v:Z) : nat*Z*Z :=
 match n with
 | O => (O,T,v)
 | S u => if T <? 0 then (n,T,v)
          else seek u (4*T-2*scale n) (v+3*T)
 end.
Definition stopped p h x n T v :=
 let t:=(p-n)%nat in let q:=(p+t)%nat in
 (h<n<=p)%nat /\ (t<=n+3)%nat /\ clock p x t n T /\
 T< -marginSize p /\ (t<>O -> -2*scale (S n)<=T) /\
 6<=v /\ 6<=reserve q T /\
 aim (childWord q) (Z.to_N (reserve q T))=T+scale (S q).
Lemma reach_negative p h x n t q a b G :
 let T:=lowAim q a G in
 digits p h x -> clock p x t n T -> q=(p+t)%nat -> (h<n)%nat ->
 (t<=n+3)%nat -> (t<>O -> -2*scale (S n)<=T) ->
 (a<=LpN (S q))%N -> (6<=G)%N -> T<0 ->
 stopped p h x n T (label a b) /\
 forall l rr, pos q a b G n l rr -[tm]->* freshAt q n T (label a b) l rr.
Proof.
 intros T D C Q H L M B F Neg.
 pose proof (proj1 D) as Size. pose proof (proj1 C) as Sum.
 pose proof (far_enough _ _ _ _ _ _ D C ltac:(lia) Neg) as N0.
 assert (R:6<=reserve q T).
 { pose proof (kapG_le 3 q). unfold reserve. unfold marginSize in N0. lia. }
 split.
 - unfold stopped. replace (p-n)%nat with t by lia. replace (p+t)%nat with q by lia.
   split;[lia|]. split;[exact L|]. split;[exact C|]. split;[exact N0|].
   split;[exact M|]. split;[unfold label;lia|]. split;[exact R|].
   apply child_shift;lia.
 - exact (low_descent q a b G n ltac:(lia) ltac:(lia) F ltac:(fold T;lia)).
Qed.
Theorem seek_run p h x :
 digits p h x -> (0<=x -> good p h x) ->
 forall n t q a b G,
 let T:=lowAim q a G in
 clock p x t n T -> q=(p+t)%nat -> (h<n)%nat ->
 (t<=n+3)%nat -> (t<>O -> -2*scale (S n)<=T) ->
 (a<=LpN (S q))%N -> (6<=G)%N -> (0<=T -> (2<=a)%N) ->
 let '(u,Y,v):=seek n T (label a b) in
 stopped p h x u Y v /\
 forall l rr, pos q a b G n l rr -[tm]->* freshAt (p+(p-u)) u Y v l rr.
Proof.
 intros D Good. pose proof (proj1 D) as Size.
 induction n as [|n IH];intros t q a b G T C Q H L M B F I;[lia|].
 pose proof (proj1 C) as Sum.
 cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|A].
 - replace (p+(p-S n))%nat with q by lia.
   exact (reach_negative p h x (S n) t q a b G D C Q H L M B F Neg).
 - assert (X:0<=x).
   { destruct C as [_ [_ R]]. destruct t.
     - change (T=x) in R. lia.
     - destruct R as (m & P & V).
       pose proof (scale_pos (S (S n))) as U. rewrite (scaleS (S (S n))) in V.
       destruct (Z_lt_ge_dec x 0);[|lia]. pose proof (scale_pos (S t)). nia. }
   pose proof (clock_left _ _ _ _ _ _ D C A) as [J Left].
   destruct (land_before p h x t (S n) (S q) T (Good X) C ltac:(lia) A) as (w & Hit).
   destruct (low_mark q n a b G w ltac:(lia) ltac:(lia) (conj (I A) B) F Hit)
      as (i & j & R & E & Pay & Run). fold T in E,Pay.
   assert (C1:clock p x (S t) n (lowAim (S q) i (nextG n))).
   { rewrite E. exact (next_clock _ _ _ _ _ C). }
   assert (F1:(6<=nextG n)%N) by (unfold nextG;pose proof (LpN_ge5 n ltac:(lia));lia).
   pose proof (IH (S t) (S q) i j (nextG n) C1 ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(rewrite E;lia) (proj2 R) F1 (fun _=>proj1 R)) as Z.
   cbv zeta in Z. rewrite E,Pay in Z.
   destruct (seek n (4*T-2*scale (S n)) (label a b+3*T)) as [[u Y] v].
   destruct Z as [Cert Path]. split;[exact Cert|].
   intros l rr. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ (Run l rr)) (Path l rr)).
Qed.
