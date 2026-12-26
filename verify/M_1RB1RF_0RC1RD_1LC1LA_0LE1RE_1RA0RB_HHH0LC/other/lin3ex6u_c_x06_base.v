From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e227_relay lin3e368_origin lin3e577_tick lin3e93_sweep lin3ex6u_c_x06_young lin3h05_origin lin3h07_all lin3h07_free lin3h09_side lin3h13_start lin3h13_zone lin3h15_e525_depth lin3h17_prefix lin3h22_values lin3h30_ladder lin3r_rules lin3x03_pay lin3x21_open.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e93_sweep lin3e227_relay lin3h05_origin lin3h07_free lin3h09_side lin3h15_e525_depth lin3h13_zone lin3h13_start.
Import ListNotations.
From L3 Require Import lin3h17_prefix lin3h30_ladder lin3e223_place lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h17_prefix lin3h13_start lin3h13_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mature_origin ka : ka<=ka -> lin3x03_pay.anyLevel ka.
Proof. intros _. exact I. Qed.
Definition openLevel (ka:nat) : Prop := ka<=17 \/ 20<=ka /\ lin3x21_open.openTest ka=true.
Lemma step_zero n Fb tail (a:bool) s g z t c :
 let ka:=level n in ka<=ka -> openLevel ka -> lin3h05_origin.roomAtO true n 0 ->
 lin3e577_tick.goesUp (upperP ka) (balanceAt ka 17 2) z t ->
 lin3h09_side.irrFar n Fb a s g tail 0 z c ->
 exists dst:Q*tape, c -[tm]->+ dst /\ lin3h09_side.irrFar n Fb a s g tail 1 t dst.
Proof.
 intros ka K Op Room U (F & R & Side & Free). destruct Op as [L|L].
 - rewrite <-lin3h07_all.free_true in Free.
   destruct (lin3h07_free.free_upO true n Fb R 0 z t c
     ltac:(intro H;exfalso;pose proof (proj2 (lin3h05_origin.correct_dateO true (level n) 0) ltac:(left;cbn [lin3e368_origin.origin];fold ka;lia)) as Y;lia)
     Room Free U) as (dst & Run & A).
   exists dst. split;[exact Run|]. rewrite lin3h07_all.free_true in A. exact (conj F (ex_intro _ R (conj Side A))).
 - destruct (lin3ex6u_c_x06_young.up_zero n Fb R z t c ltac:(fold ka;tauto) Free U) as (dst & Run & A).
   exists dst. split;[exact Run|]. exact (conj F (ex_intro _ R (conj Side A))).
Qed.
Theorem rises_open n Fb tail (a:bool) s g z w (c:Q*tape) :
 let ka:=level n in ka<=ka -> openLevel ka -> lin3h05_origin.roomAtO true n 2 ->
 @lin3h15_e525_depth.bills true ka 0 3 z w -> (38*p4 s<=Z.of_nat g)%Z ->
 lin3h09_side.irrFar n Fb a s g tail 0 z c ->
 exists dst:Q*tape, c -[tm]->* dst /\ lin3h09_side.irrFar n Fb a s g tail 3 w dst.
Proof.
 intros ka K Op Room B Res Far.
 destruct B as (t & R0 & B).
 pose proof (test_route _ _ _ _ _ _ _ _ _ _ (riseD _ _ a s g _ _ R0)) as T0.
 assert (U:lin3e577_tick.goesUp (upperP ka) (balanceAt ka 17 2) z t) by (first [exact R0|inversion T0;assumption]).
 destruct (step_zero n Fb tail a s g z t c K Op (lin3h07_free.earlier_roomO true n 0 2 ltac:(lia) Room) U Far) as (c1 & R1 & F1).
 pose proof (bills_testsF ka 2 1 t w a s g B) as T.
 destruct (scheduleY n Fb tail 2 1 a s g t a s g w c1 ltac:(lia) ltac:(intros _;exact Room)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ T) Res F1) as (dst & R2 & F2 & _).
 exists dst. split;[|exact F2]. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ R1) R2).
Qed.
