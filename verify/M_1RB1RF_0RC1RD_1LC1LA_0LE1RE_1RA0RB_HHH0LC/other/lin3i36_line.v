From BusyCoq Require Individual62.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e34_tr lin3e41_tow lin3e565_seed lin3e636_ports lin3e666_tail lin3e674_clock lin3h05_origin lin3h07_young lin3h15_e505_step lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h18_touch lin3h20_cycle lin3h53_stack lin3i34_visit lin3i36_visit.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3h05_origin lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3h15_e505_step lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h18_cycle lin3h20_cycle.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Open Scope nat_scope.
Local Notation freeAtT := lin3h07_young.freeAtT.
Section Line.
Variables (n:nat) (QM:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Hypothesis K : 7<=ka<=17.
Hypothesis Lim : forall Q, Q<=QM -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<=QM -> lin3h05_origin.roomAtO true n Q.
Definition callV (FbN:N) : lin3e636_ports.visitState :=
 fun R u z c => freeAtT n FbN R (2*(2*u+4)+3) (rowAt ka (2*u+4) z) c /\ @rowReady true ka (2*u+4) (rfd (2*u+4-2)).
Definition callG (u:nat) : Z := callAmount ka (2*u+4) (rfd (2*u+4-2)).
Lemma call_flexible (FbN:N) : lin3e666_tail.flexible (Pnx up) (callV FbN).
Proof.
 intros R j z c T w [H Y] E. split;[|exact Y].
 unfold rowAt,lin3h15_e505_step.line in *. rewrite (@lin3h16_e512_turn.last_shape true) in *.
 cbn [lin3h15_e505_step.frame] in *.
 unfold lin3h07_young.freeAtT,lin3e20_zone.denZ in *. cbv zeta in *.
 cbn [lin3e20_zone.runsZ lv lin3e34_tr.lvOf] in *. rewrite <-E. exact H.
Qed.
Theorem call_walking (FbN:N) (M:nat) : 4*M+11<=QM ->
 lin3e674_clock.walkingVisits (Pnx up) callG M (callV FbN).
Proof.
 intros HM R j t c v Tail Hj [Far Y] Wk.
 destruct (lin3i34_visit.root_carryG n QM K Lim Room FbN R Tail R (2*j+4) t t v (callG j) c ltac:(clear;lia) ltac:(clear - HM Hj;lia)
   Y eq_refl eq_refl Wk Far) as (mid & Run & Fr).
 destruct (lin3i34_visit.root_billsG n QM K Lim Room FbN Tail (2*j+4) v mid ltac:(clear;lia) ltac:(clear - HM Hj;lia) Y Fr)
   as (dst & Run2 & Far2 & Y2).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run Run2)|].
 unfold callV. replace (2*S j+4) with (2*j+4+2) by (clear;lia).
 replace (2*j+4+2-2) with (2*j+4) by (clear;lia). exact (conj Far2 Y2).
Qed.
Theorem call_visits (FbN:N) (M:nat) : 4*M+11<=QM ->
 lin3i36_visit.visitsV (Pnx up) callG M (callV FbN).
Proof. intro HM. exact (lin3i36_visit.walking_visits _ _ _ _ (call_flexible FbN) (call_walking FbN M HM)). Qed.
End Line.
Definition botDate (l:lin3h53_stack.rowsT) (hTop:nat) : nat :=
 match l with [] => hTop | (_,_,h)::_ => lin3e565_seed.thirdDate h end.
Fixpoint aligned (l:lin3h53_stack.rowsT) (hTop:nat) : Prop :=
 match l with [] => True | (_,_,h)::l' => h=botDate l' hTop /\ aligned l' hTop end.
Fixpoint rowsOf (l:lin3h53_stack.rowsT) : list (ldat*Z) :=
 match l with [] => [] | (d,r,_)::l' => (d,r)::rowsOf l' end.
Theorem stack_state (l:lin3h53_stack.rowsT) : forall (A:lin3e636_ports.visitState) R z t c hTop,
 aligned l hTop -> lin3h53_stack.stackOver l z t -> A R (botDate l hTop) z c ->
 lin3i36_visit.stackV A (rowsOf l) R hTop t c.
Proof.
 induction l as [|[[d r] h] l IH];intros A R z t c hTop Al St H.
 - cbn in St. subst z. exact H.
 - destruct Al as [Eh Al]. destruct St as (y & O & St). cbn [rowsOf lin3i36_visit.stackV].
   apply (IH _ R y t c hTop Al St). exists z. rewrite <-Eh. exact (conj O H).
Qed.
