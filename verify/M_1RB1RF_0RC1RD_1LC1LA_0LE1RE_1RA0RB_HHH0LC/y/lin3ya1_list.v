(* lin3ya1_list (stage lin3ya1, by hand): THE FINAL LISTS OF CHECKERS.
   finalR = kidW (the child, lin3ya4) or prodF (pinch and fold: lin3ya6's prodB with the longest stop lists that have tests) or freeR (the base).
   finalL = lineF or freeL;  lineF = lin3ya3's lineS (every line stop, a kind per row) with one more passing stop, CrossFour over the drop (lin3ya9_lcover.four_drop_line, test fourDropT).
   Stops of prodF: those of prodTB, and MergeTwo with the shorter child (dropR), CrossOne on its whole band (wholeR), CrossTwo / CrossFour lean (leanR), the fourth merge (lin3ya5_test.quadS).
   lin3xv3 / lin3xv8 (late and nested crossing) have theorems and no number test, so they are not here.
   CONTAINED, for all tables: checkR, checkL of lin3ya1_all at every width; lin3xu1's allM6 with no condition on the route, and allLM6, at 1024 bits (all_in, lines_final).
   halt_in_named_final, never_halts_unless_final: the conditional theorem of lin3ya1_named over these lists (a reduction, not a proof that the machine never halts).
   No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3r_rules lin3e221_loop lin3xs4_reg lin3xh0_reg lin3w48_fast lin3xe2_num lin3ya0_width lin3ya0_free lin3ya3_prod lin3ya1_cond lin3ya1_wide lin3ya1_all lin3ya6_prod.
From L3 Require lin3xh0_line lin3ya7_incl lin3ya3_stops lin3ya3_lstop lin3ya9_lcover lin3ya9_lpass lin3h92_meter lin3ya0_z_w48_c_y01g_num lin3ex1_levels lin3xw5_use lin3ya1_named lin3ya4_all lin3ya3_wire lin3ya3_line lin3ya3_z_xs4_stop lin3ya5_test lin3ya1_incl lin3xu1_reg lin3xu1_line lin3xs4_stop lin3xs9_l324 lin3xt1_l356 lin3xu1_t335 lin3xs1_l287 lin3xp7_l274 lin3e83_law lin3e699_guard lin3xu9_reg lin3xp1_stop lin3xm8_stop
 lin3ya8_z_xu9_test lin3ya8_z_xu9_reg lin3ya8_z_xu5_stop lin3ya8_z_xu6_branch lin3ya8_z_xu6_stop lin3ya0_z_xp1_reg.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:Width}.
(* 1. three stops as tests of the product *)
Definition onRoute (T:nat->Z->bool) : stopTest := fun n0 _ Q => let k:=level (S n0) in (if m2 k then true else m3 k) &&& T k Q.
Lemma route_sound T : (forall n0 z Q,level (S n0)=z+7 -> 1<=z -> (64<=lin3e83_law.pK (level (S n0)))%Z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> T (level (S n0)) Q=true ->
  Z.of_nat (lin3e699_guard.lastTurn (level (S n0)))=Q /\ lin3ya3_z_xs4_stop.StopOK (S n0) z (S (lin3e699_guard.lastTurn (level (S n0))))) -> oneSound (onRoute T).
Proof.
 intro H. split.
 - intros n0 s Q E. unfold onRoute in E. cbv zeta in E. apply both in E. exact (route_not n0 (proj1 E)).
 - intros n0 z Kz Z1 P s Q E. unfold onRoute in E. cbv zeta in E. apply both in E. destruct E as (R & E). destruct (H n0 z Q Kz Z1 P (lin3xs4_reg.route_ok n0 R) E) as (V & S). split;[exact V|]. intros _ _. exact S.
Qed.
Definition dropR : stopTest := onRoute lin3ya8_z_xu9_test.dropK.
Theorem dropR_sound : oneSound dropR.
Proof.
 apply route_sound. intros n0 z Q Kz Z1 P M E. destruct (lin3ya8_z_xu9_test.drop_ok (level (S n0)) Q ltac:(clear - Kz;lia) E) as (V & D). split;[exact V|].
 destruct M as [M|M];[exact (lin3ya8_z_xu9_reg.drop_stop_pinch n0 z Kz Z1 M D)|exact (lin3ya8_z_xu9_reg.drop_stop_fold n0 z Kz Z1 M D)].
Qed.
Definition leanR : stopTest := onRoute lin3ya8_z_xu6_branch.leanCrossT.
Theorem leanR_sound : oneSound leanR.
Proof.
 apply route_sound. intros n0 z Q Kz Z1 P M E. destruct (lin3ya8_z_xu6_branch.lean_cross_ok (level (S n0)) Q ltac:(clear - Kz;lia) E) as (V & D). split;[exact V|]. apply lin3ya8_z_xu6_stop.part_ok.
 destruct D as [D|D];[exact (lin3ya8_z_xu6_stop.two_all n0 z Kz Z1 P M D)|exact (lin3ya8_z_xu6_stop.four_all n0 z Kz Z1 P M D)].
Qed.
Definition wholeR : stopTest := onRoute lin3ya0_z_xp1_reg.oneAnyT.
Theorem wholeR_sound : oneSound wholeR.
Proof.
 apply route_sound. intros n0 z Q Kz Z1 P M E. destruct (lin3ya0_z_xp1_reg.one_any_ok (level (S n0)) Q ltac:(clear - Kz;lia) E) as (V & D). split;[exact V|].
 exact (lin3ya8_z_xu5_stop.one_whole_stop n0 z Kz Z1 P M D).
Qed.
Definition oneF : stopTest := orS dropR (orS leanR (orS wholeR (orS lin3ya5_test.quadS oneW))).
Theorem oneF_sound : oneSound oneF.
Proof. exact (orS_one _ _ dropR_sound (orS_one _ _ leanR_sound (orS_one _ _ wholeR_sound (orS_one _ _ lin3ya5_test.quad_sound oneW_sound)))). Qed.
Lemma oneF_old n0 s Q : oneW n0 s Q=true -> oneF n0 s Q=true.
Proof. intro H. unfold oneF. do 4 apply orS_keep. exact H. Qed.
(* 2. pinch and fold *)
Definition prodF : nat->nat->anyLevel->bool := bothB oneF twoAll.
Theorem prodF_reg : regSoundF prodF. Proof. exact (bothB_reg _ _ oneF_sound twoAll_sound). Qed.
Theorem prodF_kid : kidSoundF prodF. Proof. exact (bothB_kid _ _ oneF_sound twoAll_sound). Qed.
Theorem prodF_keep n0 z t : prodTB n0 z t=true -> prodF n0 z t=true.
Proof. unfold prodTB,prodF. destruct t as [r|r|r];cbn [bothB];[|discriminate|];exact (prodB_more oneW twoAll oneF twoAll n0 z _ (fun s Q=>oneF_old n0 s Q) (fun s Q A=>A)). Qed.
(* the line: CrossFour over the drop as one more passing stop *)
Definition fourDropT : lin3ya3_line.passTest := fun k Q => lin3ya0_z_w48_c_y01g_num.underT k Q (19208*266864896) 4091 &&& lin3ya0_z_w48_c_y01g_num.overT k Q (5*266864896) 1.
Theorem fourDrop_ok : lin3ya3_lstop.passK lin3ya3_lstop.KPass fourDropT.
Proof.
 intros N Q K9 K41 Tu H. unfold fourDropT in H. apply both in H. destruct H as (A & B). destruct (lin3ya0_z_w48_c_y01g_num.band_base N Q Tu) as (E & Y & P).
 apply (lin3ya0_z_w48_c_y01g_num.under_ok _ _ Q E Y (19208*266864896) 4091 ltac:(discriminate) ltac:(discriminate)) in A.
 apply (lin3ya0_z_w48_c_y01g_num.over_ok _ _ Q E Y (5*266864896) 1 ltac:(discriminate) ltac:(discriminate)) in B.
 apply (lin3ya9_lcover.four_drop_line N K9 K41). unfold lin3ya9_lpass.fourDropL. cbv zeta. revert A B. generalize (lin3h92_meter.measuredL (level N) (lin3h92_meter.lastTurnL (level N))) (2^lin3e83_law.pK (level N))%Z. clear. intros. lia.
Qed.
Definition passD : lin3ya3_line.passTest := lin3ya3_line.orP (lin3ya3_stops.stopS lin3ya3_lstop.KPass) fourDropT.
Theorem passD_ok : lin3ya3_lstop.passK lin3ya3_lstop.KPass passD. Proof. exact (lin3ya3_lstop.orPK _ _ _ (lin3ya3_stops.stopS_ok lin3ya3_lstop.KPass) fourDrop_ok). Qed.
Definition lineF : nat->lin3xh0_line.anyLine->bool := lin3ya7_incl.lineV passD (lin3ya3_stops.stopS lin3ya3_lstop.KLift) (lin3ya3_stops.stopS lin3ya3_lstop.KFull) lin3ya3_wire.tabS.
Theorem lineF_line : lineSoundF lineF.
Proof. exact (lin3ya7_incl.lineV_line _ _ _ _ passD_ok (lin3ya3_stops.stopS_ok lin3ya3_lstop.KLift) (lin3ya3_stops.stopS_ok lin3ya3_lstop.KFull) lin3ya3_wire.tabS_given). Qed.
Theorem lineF_keep N t : lin3ya3_wire.lineS N t=true -> lineF N t=true.
Proof. exact (lin3ya7_incl.lineV_keep lin3ya3_wire.tabS lin3ya3_wire.tabS (fun _ _ P=>P) _ _ _ _ _ _ (fun k Q P=>f_equal (fun b:bool=>if b then true else fourDropT k Q) P) (fun _ _ P=>P) (fun _ _ P=>P) N t). Qed.
End WidthS.
(* 3. THE LISTS *)
Definition finalR : checkerR := fun w=>orR (@lin3ya4_all.kidW w) (orR (@prodF w) (@freeR w)).
Definition finalL : checkerL := fun w=>orL (@lineF w) (@freeL w).
Theorem kid_soundR : soundR (@lin3ya4_all.kidW). Proof. intro w. exact (conj (@lin3ya4_all.kidW_reg w) (@lin3ya4_all.kidW_kid w)). Qed.
Theorem prodF_soundR : soundR (@prodF). Proof. intro w. exact (conj (@prodF_reg w) (@prodF_kid w)). Qed.
Theorem finalR_sound : soundR finalR. Proof. exact (sound_orR _ _ kid_soundR (sound_orR _ _ prodF_soundR base_soundR)). Qed.
Theorem finalL_sound : soundL finalL. Proof. exact (sound_orL _ _ (fun w=>@lineF_line w) base_soundL). Qed.
(* 4. WHAT IS CONTAINED *)
Theorem kid_final w n0 z t : @lin3ya4_all.kidW w n0 z t=true -> finalR w n0 z t=true. Proof. exact (orR_new _ _ n0 z t). Qed.
Theorem prodF_final w n0 z t : @prodF w n0 z t=true -> finalR w n0 z t=true. Proof. intro H. exact (orR_keep _ _ n0 z t (orR_new (@prodF w) (@freeR w) n0 z t H)). Qed.
Theorem free_final w n0 z t : @freeR w n0 z t=true -> finalR w n0 z t=true. Proof. intro H. exact (orR_keep _ _ n0 z t (orR_keep (@prodF w) (@freeR w) n0 z t H)). Qed.
Theorem checkR_final w n0 z t : checkR w n0 z t=true -> finalR w n0 z t=true.
Proof. intro H. unfold checkR,orR in H. destruct (@prodTW w n0 z t) eqn:E;[exact (prodF_final w n0 z t (@prodF_keep w n0 z t (@prodTB_keep w n0 z t E)))|exact (free_final w n0 z t H)]. Qed.
Theorem checkL_final w N t : checkL w N t=true -> finalL w N t=true.
Proof. intro H. unfold checkL,orL in H. destruct (@lin3ya3_line.lineT w N t) eqn:E;[exact (orL_new _ _ N t (@lineF_keep w N t (@lin3ya3_wire.keep_lineT w N t E)))|exact (orL_keep _ _ N t H)]. Qed.
Theorem lineS_final w N t : @lin3ya3_wire.lineS w N t=true -> finalL w N t=true. Proof. intro H. exact (orL_new _ _ N t (@lineF_keep w N t H)). Qed.
Theorem cover_final k : coverP checkR checkL k -> coverP finalR finalL k.
Proof. exact (cover_more checkR finalR checkL finalL k checkR_final checkL_final). Qed.
(* the old merged checkers, every route *)
Theorem all_in n0 z t : lin3xu1_reg.allM6 n0 z t=true -> finalR w1024 n0 z t=true.
Proof.
 intro H. destruct (Nat.eq_dec (level (S n0) mod 4) 0) as [M|M];[|exact (checkR_final _ _ _ _ (lin3ya1_incl.regs_in n0 z t H M))].
 pose proof (lin3ya4_all.kids_in n0 z t H M) as K. unfold orR in K. destruct (@lin3ya4_all.kidW w1024 n0 z t) eqn:E;[exact (kid_final _ _ _ _ E)|exact (free_final _ _ _ _ K)].
Qed.
Theorem lines_final N t : lin3xu1_line.allLM6 N t=true -> finalL w1024 N t=true. Proof. intro H. exact (checkL_final _ _ _ (lin3ya1_incl.lines_in N t H)). Qed.
(* controls, by inclusion *)
Theorem final324 : finalR w1024 319 317 (Reg lin3xs9_l324.table)=true. Proof. exact (all_in _ _ _ (lin3xu1_reg.keep_firstT _ _ _ lin3xs9_l324.checked)). Qed.
Theorem final356 : finalR w1024 351 349 (Reg lin3xt1_l356.table)=true. Proof. exact (all_in _ _ _ (lin3xu1_reg.keep_kidHG _ _ _ lin3xt1_l356.checked)). Qed.
Theorem final335 : finalR w1024 330 328 (Reg lin3xu1_t335.table)=true. Proof. exact (checkR_final _ _ _ _ lin3ya1_incl.accept335). Qed.
Theorem final287 : finalR w1024 282 280 (Reg lin3xs1_l287.table)=true. Proof. exact (prodF_final _ _ _ _ (@prodF_keep w1024 _ _ _ (@prodTB_keep w1024 _ _ _ lin3ya1_incl.accept287))). Qed.
Theorem final274 : finalR w1024 269 267 (Reg lin3xp7_l274.table)=true. Proof. exact (prodF_final _ _ _ _ (@prodF_keep w1024 _ _ _ (@prodTB_keep w1024 _ _ _ lin3ya1_incl.accept274))). Qed.
(* 5. THE CONDITIONAL THEOREM over the final lists: a reduction with one hypothesis, the line's root and rows *)
Theorem halt_in_named_final GT : (forall k,287<=k -> k mod 4=1 -> coverP finalR finalL k \/ lin3ex1_levels.stepAt k \/ lin3xw5_use.lineRests GT k) -> halts tm c0 -> exists k,287<=k /\ lin3ya1_named.namedL GT k.
Proof. exact (lin3ya1_named.halt_in_named finalR finalL finalR_sound finalL_sound GT). Qed.
Theorem never_halts_unless_final GT :
 (forall k,287<=k -> k mod 4=1 -> coverP finalR finalL k \/ lin3ex1_levels.stepAt k \/ lin3xw5_use.lineRests GT k) ->
 (forall k,287<=k -> lin3ya1_named.namedL GT k -> coverP finalR finalL k \/ lin3ex1_levels.stepAt k) -> ~halts tm c0.
Proof. exact (lin3ya1_named.never_halts_unless finalR finalL finalR_sound finalL_sound GT). Qed.
