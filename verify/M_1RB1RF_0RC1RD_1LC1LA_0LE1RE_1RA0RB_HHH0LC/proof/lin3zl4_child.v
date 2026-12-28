From L3 Require Import b2_to_s3_walk c6_to_z09_h2 d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e101_to_i18_meter e107_to_e472_return
 e110_to_e766_turn e111_conv_to_int e112_to_e216_room e121_to_e202_path e122_to_i44_rear e131_to_f79_base e134_to_i06_rear e137_to_e293_walk
 e17_to_e54_endl e206_to_e618_low e209_to_zq_tail e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift
 e235_to_x75_room e237_to_xx0_contact e25_to_e67_next e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e331_to_e709_stage e33_to_e108_tow
 e35_to_e702_origin e37_to_e127_toti e445_to_i49_final e450_to_xw2_fold e453_to_e453_pinch e456_to_i05_res e478_to_f03_fits e488_to_e607_rise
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
Import lin3zq_tail Individual62 ES_v3 Arith Lia List ZArith NArith lin3e108_l1s lin3e525_relay lin3e134_tok lin3e699_pin lin3r_rules lin3e221_loop
 lin3e223_cycle lin3e36_res lin3e137_cnt lin3e368_origin lin3e705_end lin3e706_single lin3f01_tight lin3f01_trail lin3f01_site lin3f02_child lin3f02_last
 lin3e91_chain lin3e502_date lin3e700_space lin3e308_test lin3e699_guard lin3e787_stop lin3e787_shift lin3e787_site lin3e35_kap ListNotations.
Local Open Scope nat_scope.
Lemma turn_bad : turnsOK 4 49=false. Proof. vm_cast_no_check (eq_refl false). Qed.
Lemma which : chooseStop 4 49=CrossThree. Proof. vm_cast_no_check (eq_refl CrossThree). Qed.
Theorem stop4 : stopSpec 4 (20+8*(49+2)) (3+2*(49+2)) CrossThree.
Proof. pose proof (lin3e787_stop.stop_at 4 49 ltac:(lia) ltac:(vm_compute;lia) turn_bad) as H. rewrite which in H. exact H. Qed.
Lemma room4 : partialSpace 0 49.
Proof.
 split;[vm_compute;lia|]. split;[rewrite count4;vm_compute;lia|].
 unfold lin3e36_resK.fitsK. assert (P:Z.of_nat (PbK (level 0))=1960%Z) by (vm_compute;reflexivity).
 split;[vm_compute;lia|]. change (pairBase (level 0) false (18+4*49)) with 422. change (i0K (level 0)) with 4. change (level 0) with 4 in *. lia.
Qed.
Lemma turns216 : turnsLeft 1 216=27.
Proof. unfold turnsLeft. rewrite count4,left4. reflexivity. Qed.
Lemma offset4 : tailOffset 1=21%Z.
Proof. unfold tailOffset. rewrite left4. reflexivity. Qed.
Theorem shift_child rear c : beforeShift 0 49 rear c -> exists g R dst,
 c -[tm]->+ dst /\ tailData 0 49 rear CrossThree 216 428 106 g R /\ (lin3e37_lean.L6K 4<=g)%N /\
 atChild 1 (Fb1R 1) (tailSeed 1+1) (trlG 4 g (finalPlan 0 216)) (rearRuns 0 216 428 106 g R) dst.
Proof.
 intro A. destruct (select_pair 0 49 rear c CrossThree room4 stop4 A) as (c1 & R1 & S1).
 destruct (tail_three_strip 0 49 rear c1 room4 stop4 (proj1 gap4) S1) as (c2 & R2 & h & a & t & g & R & D & G & T).
 pose proof D as D0. destruct D0 as (Ea & s & m & C & Eh & Et & _). change (18+4*49) with 214 in Eh. subst h.
 assert (Et':t=106) by exact Et. assert (Ea':a=428) by exact Ea. clear Et Ea. subst t a.
 destruct (tail_child 0 (Fb1R 1) 216 428 106 g R c2 eq_refl left4 eq_refl ltac:(rewrite count4;lia) T) as (c3 & R3 & Ch).
 exists g,R,c3. split;[exact (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ R1 R2) R3)|]. exact (conj D (conj G Ch)).
Qed.
End J4_s1.
Section J4_s3.
Import lin3zq_tail lin3e221_loop Individual62 ES_v3 lin3r_rules lin3b2_rle lin3e20_zone List Arith Lia NArith ZArith Bool lin3e223_place lin3e525_bridge
 ListNotations lin3e700_space lin3e223_cycle lin3e91_chain lin3e699_guard lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Opaque lastTurn previousGaps.
(* as in lin3e787_shift, the bottom a variable: one date step, with each condition on numbers stated by itself *)
Theorem step_exact n Fb R q z z' c : let k:=level n in
 lin3e502_date.first_date k<=q -> 2*(18+4*S q)<=lin3e137_cnt.cntA (S n) false ->
 lin3e36_resK.fitsK k (lin3e368_origin.pairBase k false (18+4*q)+10) -> lin3e699_guard.turnsOK k q=true ->
 lin3e525_tick.Rise (upperP k) (lin3h05_origin.atDateO false k q) z z' ->
 lin3h05_origin.freeAt n Fb R q z c -> exists dst,c -[tm]->+ dst /\ lin3h05_origin.freeAt n Fb R (S q) z' dst.
Proof.
 intros k L N F T U H.
 assert (G:lin3e223_cycle.gates k (20+8*(q+2)) (3+2*(q+2))).
 { apply (lin3e308_test.gates_test k _ _ ltac:(unfold k,level;lia) (lin3e525_relay.current_range k (q+2) ltac:(lia))).
   unfold lin3e699_guard.turnsOK,lin3e699_guard.charge in T. rewrite Z.ltb_lt in T. rewrite lin3e699_guard.meter_formula. exact T. }
 replace (20+8*(q+2)) with (20+8*q+8*2) in G by lia.
 replace (3+2*(q+2)) with (3+2*q+2*2) in G by lia.
 exact (lin3e673_free.walk_budgetO false n Fb R q z c R z' L (conj N (conj F G)) H
   (fun X Y=>lin3e103_asc.ascV_W _ _ _ _ _ _ (lin3e525_tick.rise_sound _ _ _ _ U X) Y R)).
Qed.
Lemma turn48 : lin3e699_guard.turnsOK 4 48=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma fits48 : lin3e36_resK.fitsK 4 424.
Proof. unfold lin3e36_resK.fitsK. assert (P:Z.of_nat (lin3e35_kap.PbK 4)=1960%Z) by (vm_compute;reflexivity). change (lin3e36_res.i0K 4) with 4. lia. Qed.
Theorem step48 Fb R z z' c : lin3e525_tick.Rise (upperP 4) (lin3h05_origin.atDateO false 4 48) z z' ->
 lin3h05_origin.freeAt 0 Fb R 48 z c -> exists dst,c -[tm]->+ dst /\ lin3h05_origin.freeAt 0 Fb R 49 z' dst.
Proof.
 intros U H. exact (step_exact 0 Fb R 48 z z' c (Nat.le_0_l _) ltac:(rewrite count4;lia) fits48 turn48 U H).
Qed.
End J4_s3.
(* The numbers that the crossing of the trail needs, at level 4 itself (lin3xt6_three.three_exit_route and lin3xt6_route.route_kid have them for higher levels). *)
Section J4_a1.
Import lin3zq_tail Individual62 ES_v3 Arith List ZArith NArith Lia Bool ListNotations lin3e35_kap lin3e37_lean lin3e36_res lin3e705_end lin3e109_num
 lin3e112_join lin3f01_tight.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque firstCount firstTag.
Lemma seed1 : tailSeed 1=1. Proof. unfold tailSeed. rewrite left4. reflexivity. Qed.
Lemma lean4 : lin3v21_three.leanHead 0 216 106.
Proof.
 unfold lin3v21_three.leanHead. cbv zeta. rewrite offset4,seed1,turns216. exact head4.
Qed.
End J4_a1.
(* From the exit of the last contact (tailData 0 49) to the child behind the root gaps. *)
Section J4_a3.
Import lin3zq_tail lin3e221_loop Individual62 ES_v3 lin3r_rules lin3b2_rle List Arith Lia NArith ZArith Bool ListNotations lin3e37_lean lin3e108_l1s
 lin3e134_tok lin3e137_cnt lin3e368_origin lin3e36_res lin3e35_kap lin3f01_enter lin3e699_pin lin3f01_tight lin3e223_place lin3e20_zone lin3e705_end
 lin3f01_trail lin3f01_site lin3e700_space lin3xt6_core lin3e699_guard lin3e787_stop lin3e308_test lin3e712_rest lin3e91_chain lin3xt6_route lin3xt6_three.
Local Open Scope nat_scope.
Local Opaque trailIndex headFits measured.
Local Transparent lin3f01_trail.headFits.
Local Opaque trailIndex headFits measured.
Local Transparent lin3f01_trail.headFits.
Local Opaque previousGaps.
(* the four numbers of the route at level 4 *)
Definition kid0 : Route false 0 := kid_at 0 eq_refl left4.
Local Notation gates := lin3e223_cycle.gates.
Lemma gates49 : gates 4 (20+8*49+8) (S (S (3+2*49))).
Proof.
 pose proof turn48 as T. unfold turnsOK,lin3e699_guard.charge in T. apply Z.ltb_lt in T.
 change (gates 4 (20+8*(48+2)) (3+2*(48+2))).
 apply (lin3e308_test.gates_test 4 _ _ ltac:(lia) (lin3e525_relay.current_range 4 (48+2) (Nat.le_0_l _))).
 rewrite meter_formula. exact T.
Qed.
(* the child crosses its trail and stands behind the root gaps; the far side is a variable *)
Theorem exit4 rear h a t g R Fb : tailData 0 49 rear CrossThree h a t g R -> (L6K 4<=g)%N ->
 h=216 /\ exists e obj len,
  lin3f79_base.StepOKL (lin3e112_join.scE 1 Fb) obj len e /\ outP kid0 27 106 3 e /\
  lin3e706_join.incoming 1 (tailSeed 1+1) (trlG 4 g (lin3e706_single.finalPlan 0 h)) (lin3e706_single.rearRuns 0 h a t g R) 0inf
   =obj (den (trailRuns (lin3e712_rest.previousGaps 4 49) rear) 0inf).
Proof.
 intros TD Pay. destruct gap4 as [Gd Lr].
 pose proof (three_exit_at 0 kid0 49 rear h a t g R Fb) as X. cbv zeta in X.
 change (level 0) with 4 in X. change (18+4*49+2) with 216 in X. change (3+2*(49+2)) with 105 in X. change (18+4*49) with 214 in X. change (S 105) with 106 in X. change (S (2+105)) with 108 in X.
 destruct (X gates49 stop4 which Gd lean4 Lr room4 ltac:(rewrite count4;lia) ltac:(rewrite turns216;lia) TD Pay) as (Eh & Et & L). clear X.
 split;[exact Eh|]. rewrite turns216 in L.
 change (kidLand 0 Fb h a t g R (outP kid0 27 106 3) (trailRuns (lin3e712_rest.previousGaps 4 49) rear)) in L.
 exact L.
Qed.
(* the tape on the right of the child, with its trail *)
Definition childTape g R : side := lin3e706_join.incoming 1 (lin3e705_end.tailSeed 1+1) (lin3e108_l1s.trlG 4 g (lin3e706_single.finalPlan 0 216)) (lin3e706_single.rearRuns 0 216 428 106 g R) 0inf.
End J4_a3.
Notation childLead g := (lin3e108_l1s.trlG 4 g (lin3e706_single.finalPlan 0 216)).
Notation childRuns g R := (lin3e706_single.rearRuns 0 216 428 106 g R).
