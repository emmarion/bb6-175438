From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e226_space lin3e227_relay lin3e230_fire lin3e233_mark lin3e233_train lin3e279_rows lin3e34_tr lin3e368_origin lin3e41_tow lin3e577_tick lin3e93_sweep lin3h05_origin lin3h07_all lin3h07_free lin3h09_side lin3h13_start lin3h13_zone lin3h15_e505_step lin3h15_e525_depth lin3h16_exact lin3h16_open lin3h17_prefix lin3r_rules lin3x03_pay lin3x06_young.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h07_all lin3e93_sweep lin3e227_relay lin3h05_origin lin3h07_free lin3h09_side lin3e230_fire lin3h15_e505_step lin3h15_e525_depth lin3e233_mark lin3e233_train lin3e41_tow lin3e279_rows lin3h13_zone lin3h13_start lin3h16_open lin3h16_exact.
Import ListNotations.
From L3 Require Import lin3e226_space lin3h17_prefix lin3e223_place lin3e34_tr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h16_open lin3h16_exact lin3h17_prefix lin3h13_start lin3h13_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mature_origin ka : ka<=26 -> lin3x03_pay.anyLevel ka.
Proof. intros _. exact I. Qed.
Lemma young ka : ka<=26 -> lin3h05_origin.first_dateO true ka<=3.
Proof.
 intro H. unfold lin3h05_origin.first_dateO. change (lin3e368_origin.origin true) with 1.
 apply Nat.lt_succ_r. apply Nat.Div0.div_lt_upper_bound. lia.
Qed.
Definition openLevel (ka:nat) : Prop := ka<=17 \/ 20<=ka.
Lemma step_zero n Fb tail (a:bool) s g z t c :
 let ka:=level n in ka<=26 -> openLevel ka -> lin3h05_origin.roomAtO true n 0 ->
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
 - destruct (lin3x06_young.up_zero n Fb R z t c ltac:(fold ka;lia) Free U) as (dst & Run & A).
   exists dst. split;[exact Run|]. exact (conj F (ex_intro _ R (conj Side A))).
Qed.
Theorem rises_open n Fb tail (a:bool) s g z w (c:Q*tape) :
 let ka:=level n in ka<=26 -> openLevel ka -> lin3h05_origin.roomAtO true n 2 ->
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
Theorem stop_three n y f d :
 let ka:=level n in let e:=lin3e226_space.exitSize n in
 stopsAt ka y d ->
 testActionsD (upperP ka) (fun J=>balanceAt ka (17+8*J) (2+2*J)) 3 1 true e f (@lin3h15_e505_step.line true ka 3 (openRow ka y) [])
   false (e+third ka+3) (exitGap ka y d e f) (exitZone ka y d e).
Proof.
 intros ka e [Hd St].
 pose proof (open_scales n) as Sc. fold ka e in Sc.
 assert (J:child_size [d]=third ka) by (cbn [child_size];rewrite Hd;reflexivity).
 pose proof (stopD (upperP ka) (balanceAt ka (17+8*3) (2+2*3)) d [] _ [] (e-2) f Hd St
   ltac:(rewrite J;exact Sc)) as A.
 cbv zeta in A. rewrite J in A.
 replace (S (S (e-2))) with e in A by (unfold scales3 in Sc;lia).
 replace (3+z3 (third ka) (e-2)) with (e+third ka+3) in A by (unfold z3,scales3 in *;lia).
 change (zoneT [d] [@lin3h15_e505_step.frame true ka 3 (openRow ka y)] []) with [lvOf (dP d) (@lin3h15_e505_step.frame true ka 3 (openRow ka y))] in A.
 rewrite Hd in A at 1.
 exact (tests_snoc (upperP ka) (fun J=>balanceAt ka (17+8*J) (2+2*J)) 0 3 _ _ _ _ _ _ _ _ _ _ _ _
   (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))) A).
Qed.
