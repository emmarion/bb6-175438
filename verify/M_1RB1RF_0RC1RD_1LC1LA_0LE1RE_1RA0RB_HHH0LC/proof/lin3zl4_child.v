From L3 Require Import b2_to_s3_walk c6_to_z09_h2 d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e101_to_i18_meter e107_to_e472_return
 e110_to_e766_turn e111_conv_to_int e112_to_e216_room e121_to_e202_path e122_to_i44_rear e131_to_f79_base e134_to_i06_rear e137_to_e293_walk
 e17_to_e54_endl e206_to_e618_low e209_to_zq_tail e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift
 e235_to_x75_room e237_to_xx0_contact e25_to_e67_next e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e33_to_e108_tow
 e35_to_e702_origin e37_to_e127_toti e407_to_e490_ten e445_to_i49_final e450_to_xw2_fold e453_to_e453_pinch e456_to_i05_res e478_to_f03_fits e488_to_e607_rise
 e494_to_h10_route e556_to_i44_tape e56_to_e84_odd e702_to_xu6_ser e708_to_v21_tight e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen
 e89_to_e493_accept e89_to_e701_range f01_to_f03_head f02_to_f02_last f10_to_f10_stage h96_to_xt6_three.
(* Level 4, from date 48 to the exit of the last contact: the child is entered at date 49, crosses its trail and stands behind the gaps of the root row. *)
From Coq Require Arith Lia List ZArith NArith Bool.
From BusyCoq Require Individual62 ES_v3 BB62 Helper TM.
From L3 Require lin3e108_l1s lin3e134_tok lin3e221_loop lin3r_rules lin3e705_end lin3e35_kap lin3e105_skel lin3e109_num lin3e93_sweep lin3e707_cost
 lin3e456_mar lin3xt6_route.
Import lin3zl4_gap.
Unset Lia Cache.
Unset Nia Cache.
(* Level 4: from the last pass at date 49 (beforeShift) to the start of the child, by the general laws. The root stops by CrossThree. *)
Section J4_s1.
Import lin3zq_tail Individual62 ES_v3 Arith Lia List ZArith NArith lin3e108_l1s lin3e525_relay lin3e134_tok lin3r_rules lin3e221_loop lin3e223_cycle
 lin3e36_res lin3e137_cnt lin3e368_origin lin3e705_end lin3e706_single lin3f02_child lin3f02_last lin3e91_chain lin3e502_date lin3e700_space
 lin3e308_test lin3e699_guard lin3e787_stop lin3e787_shift lin3e787_site lin3e35_kap ListNotations.
Local Open Scope nat_scope.
Lemma turn_bad : turnsOK 4 49=false. Proof. vm_cast_no_check (eq_refl false). Qed.
Lemma which : chooseStop 4 49=CrossThree. Proof. vm_cast_no_check (eq_refl CrossThree). Qed.
Theorem stop4 : stopSpec 4 (20+8*(49+2)) (3+2*(49+2)) CrossThree.
Proof. pose proof (lin3e787_stop.stop_at 4 49 ltac:(lia) ltac:(vm_compute;lia) turn_bad) as H. rewrite which in H. exact H. Qed.
Lemma turn48 : turnsOK 4 48=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma room4 : partialSpace 0 49.
Proof. exact (turn_space 0 49 (Nat.le_0_l _) (lin3e699_bound.charge_late 4 48 turn48)). Qed.
Lemma turns216 : turnsLeft 1 216=27.
Proof. unfold turnsLeft. rewrite count4,left4. reflexivity. Qed.
Lemma offset4 : tailOffset 1=21%Z.
Proof. unfold tailOffset. rewrite left4. reflexivity. Qed.
End J4_s1.
(* The ordinary room estimate suffices through date 47.
   The exact turn test buys one more visit, at date 48. *)
Section J4_s3.
Import lin3zq_tail Arith Lia NArith ZArith lin3e223_place lin3e91_chain lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque upperP.
Theorem walk4 :
 lin3e674_clock.walkingVisits (upperP 4) (lin3e540_touch.atDate 4) 49 (lin3e669_entry.onRoot 0).
Proof.
 intros R j t c w T H Start Walk. destruct (le_dec j 47) as [Early|Last].
 - exact (lin3e673_free.free_walk 0 R j t c T w (lin3e548_count.early_room 0 j Early) Start Walk).
 - assert (j=48) by lia. subst j.
   exact (lin3e699_close.walk_exact 0 R 48 t c T w (Nat.le_0_l _) turn48 Start Walk).
Qed.
End J4_s3.
(* The count and tag select the lean case of the common trail crossing at level four. *)
Section J4_a1.
Import lin3zq_tail Individual62 ES_v3 Arith List ZArith NArith Lia Bool ListNotations lin3e35_kap lin3e37_lean lin3e36_res lin3e705_end lin3e109_num
 lin3e112_join.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma seed1 : tailSeed 1=1. Proof. unfold tailSeed. rewrite left4. reflexivity. Qed.
Lemma lean4 : lin3v21_three.leanHead 0 216 106.
Proof.
 unfold lin3v21_three.leanHead. cbv zeta. rewrite offset4,seed1,turns216. exact head4.
Qed.
End J4_a1.
(* The child starts behind the root gaps at date 49. *)
Section J4_a3.
Import lin3zq_tail lin3e221_loop Individual62 ES_v3 lin3r_rules lin3b2_rle List Arith Lia NArith ZArith Bool ListNotations lin3e37_lean lin3e108_l1s
 lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3e223_place lin3e20_zone lin3e705_end lin3e700_space lin3xt6_core
 lin3e699_guard lin3e787_stop lin3e308_test lin3e712_rest lin3e91_chain lin3xt6_route lin3xt6_three.
Local Open Scope nat_scope.
Local Opaque previousGaps.
(* the four numbers of the route at level 4 *)
Definition kid0 : Route false 0 := kid_at 0 eq_refl left4.
Definition reads4 rear g R := kidLand 0 216 428 106 g R (outP kid0 27 106 3)
 (trailRuns (previousGaps 4 49) rear).
(* At the first level the shared third crossing lands on K1. *)
Theorem shift_child rear c : lin3e787_shift.beforeShift 0 49 rear c -> exists g R dst,
 c -[tm]->+ dst /\ reads4 rear g R /\
 lin3f02_child.atChild 1 (tailSeed 1+1) (trlG 4 g (lin3e706_single.finalPlan 0 216))
   (lin3e706_single.rearRuns 0 216 428 106 g R) dst.
Proof.
 intro Start. destruct room4 as (D & Space & Fit).
 destruct (older_read false 0 49 kid0 CrossThree D Space Fit stop4 (or_introl eq_refl))
   as (_ & _ & b & Lean & Land).
 specialize (Lean eq_refl lean4). subst b.
 destruct (Land (trailRuns (previousGaps 4 49) rear) c Start) as (R & mid & Run & At & Read).
 destruct (lin3f02_last.tail_child 0 216 428 106 _ R mid eq_refl left4 eq_refl ltac:(rewrite count4;lia) At)
   as (dst & Move & Child).
 eexists. exists R,dst. split;[exact (progress_trans _ _ _ _ Run Move)|]. split;[|exact Child].
 rewrite lean_side in Read. change (lin3h94_tail.turnsLeftO false 1 (S (S (lin3h05_origin.pairsO false 49)))) with
   (turnsLeft 1 216) in Read. rewrite turns216 in Read. exact Read.
Qed.
(* the tape on the right of the child, with its trail *)
Definition childTape g R : side := lin3e706_join.incoming 1 (lin3e705_end.tailSeed 1+1) (lin3e108_l1s.trlG 4 g (lin3e706_single.finalPlan 0 216)) (lin3e706_single.rearRuns 0 216 428 106 g R) 0inf.
End J4_a3.
Notation childLead g := (lin3e108_l1s.trlG 4 g (lin3e706_single.finalPlan 0 216)).
Notation childRuns g R := (lin3e706_single.rearRuns 0 216 428 106 g R).
