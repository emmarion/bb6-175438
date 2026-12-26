(* lin3ya1_list3 (stage lin3ya1, by hand): THE THIRD VERSION OF THE FINAL LISTS.  finalR and finalL (lin3ya1_list) are contained, for all tables and widths (list_R3, list_L3).
   finalR3 = kidW3 (child), prodF3 (pinch and fold), freeR.   finalL3 = lineF3, freeL.
   kidW3  : lin3ya4's wider child checker kidW2 (contained: kid2_in), its stops followed by CrossFour in the cascade band (fourK) and late (lateK).
   prodF3 : lin3ya6_lprod.prodL (leaning rows; contains prodB), stops oneF followed by fourS and lateS (lin3ya9).
   lineF3 : lineF with the late test lateLT as its last passing stop.
   The ladder's tests of lin3xw2 (lin3ya1_list2) are not in: they wait for the cheaper form.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3xh0_line lin3ya7_incl lin3ya3_line lin3ya3_stops lin3ya3_lstop lin3ya3_wire lin3ya4_all lin3ya4_all2 lin3ya4_stops lin3ya4_stops2 lin3ya4_shortg lin3ya4_prod lin3ya4_prod2 lin3ya9_test lin3ya9_ltest lin3exk_levels lin3xu1_reg lin3xu1_line.
From L3 Require Import lin3r_rules lin3e221_loop lin3w48_fast lin3xe2_num lin3xs4_reg lin3xh0_reg lin3ya0_width lin3ya0_free lin3ya3_prod lin3ya1_cond lin3ya6_prod lin3ya6_lprod lin3ya1_list.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:Width}.
(* the child *)
Definition allS3 : lin3ya4_prod.kidStop := lin3ya4_prod.orK lin3ya4_stops2.allS2 (lin3ya4_prod.orK lin3ya9_test.fourK lin3ya9_ltest.lateK).
Theorem all_sound3 : lin3ya4_prod.kidStopSound allS3.
Proof. exact (lin3ya4_prod.orK_sound _ _ lin3ya4_stops2.all_sound2 (lin3ya4_prod.orK_sound _ _ lin3ya9_test.fourK_sound lin3ya9_ltest.lateK_sound)). Qed.
Lemma all_in3 n0 fi s Q : lin3ya4_stops2.allS2 n0 fi s Q=true -> allS3 n0 fi s Q=true. Proof. exact (lin3ya4_prod.orK_new _ _ n0 fi s Q). Qed.
Definition kidW3 : nat->nat->anyLevel->bool := orR lin3ya4_all.kidW (orR (lin3ya4_prod.kidAny allS3) (orR (lin3ya4_shortg.shortAny lin3ya4_all2.rearAll lin3exk_levels.shortT) (lin3ya4_prod2.lateAny allS3))).
Theorem kidW3_kid : kidSoundF kidW3.
Proof.
 exact (orR_kid _ _ lin3ya4_all.kidW_kid (orR_kid _ _ (lin3ya4_prod.kidAny_kid _ all_sound3) (orR_kid _ _ (lin3ya4_all2.shortRear_kid _ _ lin3ya4_all2.rear_all lin3ya4_shortg.short_root) (lin3ya4_prod2.lateAny_kid _ all_sound3)))).
Qed.
Theorem kidW3_reg : regSoundF kidW3.
Proof. exact (orR_reg _ _ lin3ya4_all.kidW_reg (orR_reg _ _ (lin3ya4_prod.kidAny_reg _) (orR_reg _ _ (lin3ya4_shortg.shortAny_reg _ _) (lin3ya4_prod2.lateAny_reg _)))). Qed.
Lemma late_keep st st' n0 z t : (forall fi s Q,st n0 fi s Q=true -> st' n0 fi s Q=true) -> lin3ya4_prod2.lateAny st n0 z t=true -> lin3ya4_prod2.lateAny st' n0 z t=true.
Proof.
 intros A. assert (G:forall r,lin3ya4_prod2.lateG st n0 z r=true -> lin3ya4_prod2.lateG st' n0 z r=true).
 { intros r H. unfold lin3ya4_prod2.lateG in *. cbv zeta in *. do 7 (apply both in H;let E:=fresh "E" in destruct H as (H & E)). rewrite H. repeat match goal with E:?a=true |- context [?a] => rewrite E end.
   match goal with E:st _ _ _ _=true |- _ => rewrite (A _ _ _ E) end. reflexivity. }
 destruct t as [r|r|r];cbn [lin3ya4_prod2.lateAny];[apply G|exact (fun H=>H)|apply G].
Qed.
Theorem kid2_in n0 z t : lin3ya4_all2.kidW2 n0 z t=true -> kidW3 n0 z t=true.
Proof.
 unfold lin3ya4_all2.kidW2,kidW3,orR. destruct (lin3ya4_all.kidW n0 z t);[reflexivity|]. destruct (lin3ya4_prod.kidAny lin3ya4_stops2.allS2 n0 z t) eqn:E;[intros _;rewrite (lin3ya4_prod.kidAny_keep _ allS3 n0 z t (all_in3 n0) E);reflexivity|].
 destruct (lin3ya4_shortg.shortAny _ _ n0 z t);[intros _|intro H;rewrite (late_keep _ allS3 n0 z t (all_in3 n0) H)];destruct (lin3ya4_prod.kidAny allS3 n0 z t);reflexivity.
Qed.
(* pinch and fold *)
Definition lateF : stopTest := orS lin3ya9_test.fourS lin3ya9_ltest.lateS.
Definition oneF3 : stopTest := orS oneF lateF.
Theorem oneF3_sound : oneSound oneF3. Proof. exact (orS_one _ _ oneF_sound (orS_one _ _ lin3ya9_test.four_sound lin3ya9_ltest.late_sound)). Qed.
Definition prodF3 : nat->nat->anyLevel->bool := bothL oneF3 twoAll.
Theorem prodF3_reg : regSoundF prodF3. Proof. exact (bothL_reg _ _ oneF3_sound twoAll_sound). Qed.
Theorem prodF3_kid : kidSoundF prodF3. Proof. exact (bothL_kid _ _ oneF3_sound twoAll_sound). Qed.
Theorem prodF_in n0 z t : prodF n0 z t=true -> prodF3 n0 z t=true.
Proof.
 assert (G:forall r,prodB oneF twoAll n0 z r=true -> prodL oneF3 twoAll n0 z r=true).
 { intros r H. refine (prodL_more oneF twoAll oneF3 twoAll n0 z r _ (fun _ _ A=>A) (prodL_keep _ _ _ _ _ H)). intros s Q A. unfold oneF3,orS. rewrite A. reflexivity. }
 unfold prodF,prodF3. destruct t as [r|r|r];cbn [bothB bothL];[apply G|exact (fun H=>H)|apply G].
Qed.
(* the line *)
Definition passL3 : lin3ya3_line.passTest := lin3ya3_line.orP passD lin3ya9_ltest.lateLT.
Theorem passL3_ok : lin3ya3_lstop.passK lin3ya3_lstop.KPass passL3. Proof. exact (lin3ya3_lstop.orPK _ _ _ passD_ok lin3ya9_ltest.lateL_ok). Qed.
Definition lineF3 : nat->lin3xh0_line.anyLine->bool := lin3ya7_incl.lineV passL3 (lin3ya3_stops.stopS lin3ya3_lstop.KLift) (lin3ya3_stops.stopS lin3ya3_lstop.KFull) lin3ya3_wire.tabS.
Theorem lineF3_line : lineSoundF lineF3.
Proof. exact (lin3ya7_incl.lineV_line _ _ _ _ passL3_ok (lin3ya3_stops.stopS_ok lin3ya3_lstop.KLift) (lin3ya3_stops.stopS_ok lin3ya3_lstop.KFull) lin3ya3_wire.tabS_given). Qed.
Theorem lineF_in N t : lineF N t=true -> lineF3 N t=true.
Proof. exact (lin3ya7_incl.lineV_keep lin3ya3_wire.tabS lin3ya3_wire.tabS (fun _ _ P=>P) _ _ _ _ _ _ (fun k Q P=>f_equal (fun b:bool=>if b then true else lin3ya9_ltest.lateLT k Q) P) (fun _ _ P=>P) (fun _ _ P=>P) N t). Qed.
End WidthS.
Definition finalR3 : checkerR := fun w=>orR (@kidW3 w) (orR (@prodF3 w) (@freeR w)).
Definition finalL3 : checkerL := fun w=>orL (@lineF3 w) (@freeL w).
Theorem finalR3_sound : soundR finalR3.
Proof. exact (sound_orR _ _ (fun w=>conj (@kidW3_reg w) (@kidW3_kid w)) (sound_orR _ _ (fun w=>conj (@prodF3_reg w) (@prodF3_kid w)) base_soundR)). Qed.
Theorem finalL3_sound : lin3ya1_cond.soundL finalL3. Proof. exact (sound_orL _ _ (fun w=>@lineF3_line w) base_soundL). Qed.
Theorem list_R3 w n0 z t : finalR w n0 z t=true -> finalR3 w n0 z t=true.
Proof.
 unfold finalR,finalR3,orR. destruct (@lin3ya4_all.kidW w n0 z t) eqn:A;[intros _;rewrite (@kid2_in w n0 z t (@lin3ya4_all2.kidW_in w n0 z t A));reflexivity|].
 destruct (@prodF w n0 z t) eqn:B;[intros _;rewrite (@prodF_in w n0 z t B)|intro H;rewrite H;destruct (@prodF3 w n0 z t)];destruct (@kidW3 w n0 z t);reflexivity.
Qed.
Theorem list_L3 w N t : finalL w N t=true -> finalL3 w N t=true.
Proof. unfold finalL,finalL3,orL. destruct (@lineF w N t) eqn:A;[intros _;rewrite (@lineF_in w N t A);reflexivity|]. intro H. rewrite H. destruct (@lineF3 w N t);reflexivity. Qed.
Theorem cover_R3 k : coverP finalR finalL k -> coverP finalR3 finalL3 k. Proof. exact (cover_more finalR finalR3 finalL finalL3 k list_R3 list_L3). Qed.
Theorem all_in_3 n0 z t : lin3xu1_reg.allM6 n0 z t=true -> finalR3 w1024 n0 z t=true. Proof. intro H. exact (list_R3 _ _ _ _ (all_in n0 z t H)). Qed.
Theorem lines_in_3 N t : lin3xu1_line.allLM6 N t=true -> finalL3 w1024 N t=true. Proof. intro H. exact (list_L3 _ _ _ (lines_final N t H)). Qed.
Theorem kid3_final w n0 z t : @kidW3 w n0 z t=true -> finalR3 w n0 z t=true. Proof. exact (orR_new _ _ n0 z t). Qed.
Theorem prod3_final w n0 z t : @prodF3 w n0 z t=true -> finalR3 w n0 z t=true. Proof. intro H. exact (orR_keep _ _ n0 z t (orR_new (@prodF3 w) (@freeR w) n0 z t H)). Qed.
Theorem line3_final w N t : @lineF3 w N t=true -> finalL3 w N t=true. Proof. exact (orL_new _ _ N t). Qed.
