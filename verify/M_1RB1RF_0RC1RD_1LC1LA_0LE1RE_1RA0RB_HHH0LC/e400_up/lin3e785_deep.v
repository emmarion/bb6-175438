From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e257_forget lin3e41_tow lin3e551_read lin3e570_row lin3e584_row lin3e634_seed lin3e635_stream lin3e636_ports lin3e637_depth lin3e653_find lin3e666_tail lin3e674_clock lin3e766_roll lin3e766_view lin3e783_test lin3e784_clock lin3e784_keep lin3e784_pass lin3e785_last lin3e785_retry lin3e785_walk lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e584_row lin3e570_row lin3e635_stream lin3e634_seed lin3e636_ports lin3e637_depth lin3e551_read lin3e257_forget lin3e653_find lin3e666_tail lin3e674_clock.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile lin3e584_plan.amount next_input lin3e695_turn.firstTest finalPrice deepState.
From L3 Require Import lin3e766_view lin3e766_roll.
Local Open Scope nat_scope.
Local Opaque retryTest retryRow retryParent.
From L3 Require Import lin3e584_row lin3e783_test lin3e784_clock lin3e784_keep lin3e784_pass lin3e785_walk lin3e785_last lin3e785_retry.
Local Open Scope nat_scope.
Local Opaque lastRuns.
Fixpoint earlyTests k i b r m {struct b} :=
 let d:=profile k i in let u:=limitAt d r m in
 retryTest d r (3+i) m u /\
 match b with
 | 0=>True
 | S a=>earlyTests k (S i) a (next_input d r 5) ((u-5-4)/4)
 end.
Fixpoint earlyRuns k i b r m w R {struct b} :=
 let d:=profile k i in let u:=limitAt d r m in
 match b with
 | 0=>lastRuns d r m w R
 | S a=>retryParent d r 5 u m
    (earlyRuns k (S i) a (next_input d r 5) ((u-5-4)/4) w R)
 end.
Theorem return_deep start n k b i r B m A D Q s :
 k=level n -> S start<=i -> k=i+b+6 -> S D=3+i -> timedE start (S D) Q ->
 rowTerms k i r b B -> trackedE start n s D Q (profile k i) r m A ->
 horizon b 10<=m<=horizon b 11 ->
 flexible (dP (profile k i)) A -> walkingVisits (dP (profile k i)) (rowIn (profile k i) r) m A ->
 earlyTests k i b r m ->
 forall R w c,deepState (profile k) i r b A R 10 w c ->
 present (profile k (i+b)) (finalPrice (profile k) i r b) 10 w ->
 phaseR (visible w)=1 ->
 exists dst,c -[tm]->* dst /\ A (earlyRuns k i b r m w R) m [] dst.
Proof.
 induction b as [|b IH] in i,r,B,m,A,D,Q,s |- *;intros E L K I0 T F V M Flex Walk Test.
 - rewrite Nat.add_0_r.
   exact (last_back n k i r B m A D Q ltac:(lia) K F (proj1 V) M Flex Walk (proj1 Test)).
 - intros R w c Start P Phase.
   destruct (pass_early start n k b i r B m A D Q s E L K I0 T F V M)
     as (C & J & G & W).
   replace (i+S b) with (S i+b) in P by lia.
   assert (Pos:0<horizon b 10).
   { destruct b; cbn [horizon]; unfold parent_age;lia. }
   destruct (walk_early n k i b r B m 5 A D Q ltac:(lia) K F (proj1 V)
     (or_intror eq_refl) Flex Walk ltac:(lia)) as (Fl & Wlk).
   destruct (IH (S i) _ C _ _ (S D) (shiftedDate Q 5) _ E ltac:(lia) ltac:(lia) ltac:(lia)
     (next_time _ _ _ T) G W J Fl Wlk (proj2 Test) R w c Start P Phase) as (mid & Run & Mid).
   destruct (retry_early n k i b r B m 5 A D Q ltac:(lia) K F (proj1 V)
     (or_intror eq_refl) Flex Walk (proj1 Test) ltac:(lia) _ mid Mid) as (dst & Step & End).
   exists dst. exact (conj (evstep_trans _ _ _ _ Run Step) End).
Qed.
