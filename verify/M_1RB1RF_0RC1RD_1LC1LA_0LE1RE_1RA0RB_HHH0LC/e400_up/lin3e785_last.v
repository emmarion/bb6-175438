From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e257_forget lin3e41_tow lin3e551_read lin3e570_row lin3e584_row lin3e647_cut lin3e647_price lin3e653_find lin3e666_tail lin3e674_clock lin3e729_quiet lin3e732_parent lin3e766_roll lin3e783_service lin3e783_test lin3e784_bounds lin3e785_ready lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_row lin3e570_row lin3e551_read lin3e257_forget lin3e647_cut lin3e647_price lin3e653_find lin3e666_tail lin3e674_clock lin3e729_quiet lin3e732_parent.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile lin3e584_plan.amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
From L3 Require Import lin3e766_roll.
Local Open Scope nat_scope.
Local Opaque retryTest.
From L3 Require Import lin3e584_row lin3e783_test lin3e783_service lin3e784_bounds lin3e732_parent lin3e729_quiet lin3e785_ready.
Local Open Scope nat_scope.
Definition lastRuns d r m w R :=
 let u:=limitAt d r m in
 returnedRuns d r u m (advanceFields d r 10 (u-10) (visible w))
   (runsZ (Pnx (dP d)) (List.tl w) R).
Lemma last_back n k i r B m A D Q :
 let d:=profile k i in let u:=limitAt d r m in
 1<=i -> k=i+0+6 -> rowTerms k i r 0 B -> capped n D Q d r m A ->
 10<=m<=11 ->
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A ->
 retryTest d r (3+i) m u ->
 forall R w c,A R 10 w c -> present d r 10 w -> phaseR (visible w)=1 ->
 exists dst,c -[tm]->* dst /\ A (lastRuns d r m w R) m [] dst.
Proof.
 intros d u I0 K F Cap L Flex Walk Pay R w c Start P Phase.
 pose proof (input_rules k i r 0 B 5 I0 K F) as Rules.
 pose proof (covered_age k i 0 r B I0 K F) as Low.
 pose proof (limit_spec d r m) as H. fold u in H.
 pose proof (proj1 (cut_or_keep n D Q d r m A 5 10 u ltac:(lia) (proj1 L) Low Rules Cap H)) as T.
 pose proof (proj1 H) as U.
 unfold lastRuns. fold u.
 destruct (Nat.eq_dec u 10) as [Eq|N].
 - rewrite Eq in Pay,H |- *. change (advanceFields d r 10 (10-10) (visible w)) with (visible w).
   pose proof (ready_early k i r 0 B m I0 K F) as Ready. fold d u in Ready.
   rewrite Eq in Ready.
   exact (roll_retry A d r (3+i) 10 m w R c Flex Walk H Ready Pay Start P
     ltac:(unfold clearA;intro Y;discriminate)).
 - assert (E:u=m) by lia. rewrite E.
   destruct (quiet_exact d r 10 (m-10) w
      (fun v J => proj1 (proj2 (proj2 Rules)) v (proj2 (proj2 H) v ltac:(lia))) P ltac:(lia))
     as (z & Run & End & G & V).
   destruct (proj1 (proj1 Cap) R 10 w c (m-10) false 0 z ltac:(lia) ltac:(lia) Start Run)
     as (dst & Move & Next).
   replace (10+(m-10)) with m in End,Next by lia.
   exists dst. split;[exact (progress_evstep _ _ _ Move)|].
   rewrite <-V,<-G. unfold returnedRuns. rewrite Nat.ltb_irrefl. cbn [andb].
   unfold afterPasses. rewrite Nat.sub_diag.
   exact (Flex _ _ _ _ _ [] Next (proj2 (clock_keep _ _ _ _ R End))).
Qed.
