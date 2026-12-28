(* 44 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c5_to_f84_kind c5_to_xv5_slot d0_to_e18_cycle e101_to_i18_meter e112_to_e216_room e122_to_i44_rear e131_to_f79_base
 e134_to_i06_rear e137_to_e293_walk e197_to_e356_size e206_to_e618_low e209_to_zq_tail e20_to_xh4_ser e210_to_e690_price e21_to_e196_balance e221_to_e308_gate
 e225_to_e226_exit e227_to_e373_lift e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf e311_to_e525_entry e318_to_i23_rows e326_to_e326_convert
 e331_to_e709_stage e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e478_to_f03_fits
 e488_to_e607_rise e494_to_h10_route e495_to_e498_short e556_to_i44_tape e623_to_w03_size e702_to_xd9_head e702_to_xu6_ser e708_to_v21_tight e726_to_xu2_inst
 e74_to_e96_ind e768_to_ya5_kstop e774_to_e775_base e774_to_xu9_res e83_to_e105_model e84_to_e734_frozen e89_to_e701_range ex4_to_xp0_read exi_to_xx3_fit
 exv_to_zg_exit f01_to_f03_head f01_to_xw2_walk f10_to_f10_stage f80_to_xv9_deep h90_to_h90_root h95_to_xx3_read h96_to_xt6_three i38_to_x03_budget
 v06_to_x47_face xm9_to_xs8_wroute.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation siteR := lin3xs4_stop.siteR.

Module lin3v17_lsize.
Import lin3e41_tow lin3e221_loop lin3e20_zone lin3e223_place lin3e35_kap.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation altitude := lin3e584_plan.altitude.
Local Opaque upperP.
Lemma rowp_pl k J : lin3i25_sizes.rowP (lin3e38_lvl.PL k 2) J=lin3e38_lvl.PL k (2+J).
Proof. induction J as [|J IH];[reflexivity|]. replace (2+S J) with (S (2+J)) by lia. change (lin3i25_sizes.rowP (lin3e38_lvl.PL k 2) (S J)) with (Pnx (lin3i25_sizes.rowP (lin3e38_lvl.PL k 2) J)). rewrite IH. reflexivity. Qed.
Lemma top_is_row k z : k=z+7 ->
 dP (profile k (S z))=lin3i25_sizes.rowP (Pnx (lin3e223_place.upperP k)) (k-4).
Proof.
 intro K. rewrite lin3e684_depth.price_at.
 change (Pnx (lin3e223_place.upperP k)) with (lin3e38_lvl.PL k 2). rewrite rowp_pl. f_equal. lia.
Qed.
(* At the top row the remaining gap is the initial gap less one per row. *)
Lemma top_heights n z :
 let k:=level n in let T:=dP (profile k (S z)) in
 let e:=lin3e226_space.exitSize n in let C:=Pnx (lin3e223_place.upperP k) in
 k=z+7 ->
 4*lin3i25_sizes.farE e C (k-4)+22*P0K k+38=4*T+4*(z+3) /\
 4*lin3i25_sizes.farX e C (k-4)+22*P0K k+22=8*T+4*(z+3).
Proof.
 intros k T e C K.
 pose proof (lin3i25_sizes.exit_gap n) as Gap. pose proof (lin3i25_sizes.exit_ten n) as H.
 pose proof (top_is_row k z K) as Top. fold e C k in Gap,H. fold C T in Top.
 pose proof (lin3i25_sizes.farE_balance e C (k-4) ltac:(lia)).
 rewrite (lin3i25_sizes.farX_step e C (k-4) ltac:(lia)). lia.
Qed.
(* The next line fits between the top entry plus five level prices
   and the top exit less the sixteen places needed for the gap. *)
Definition handWin n z v : Prop :=
 let k:=level n in let e:=lin3e226_space.exitSize n in let C:=Pnx (upperP k) in
 lin3i25_sizes.farE e C (z+3)+5*P0K k+26<=v /\
 v+16<=lin3i25_sizes.farX e C (z+3).
Local Transparent lin3e223_place.upperP.
Lemma line_range n z v p :
 let ka:=level n in let T:=dP (profile ka (S z)) in let A1:=altitude ka (S z) in
 let e:=lin3e226_space.exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let f:=lin3i25_sizes.farX e C (ka-4) in
 ka=z+7 -> handWin n z v -> Pnx T+(2+v+f)<=p<=Pnx T+(2+v+f)+2 -> lin3f49_tail.tailRange ka (S z) p.
Proof.
 intros ka T A1 e C f K Win Pw.
 unfold lin3f49_tail.tailRange. cbv zeta. fold T A1.
 unfold handWin in Win. cbv zeta in Win. fold ka e C in Win.
 replace (z+3) with (ka-4) in Win by lia. fold f in Win.
 pose proof (lin3v05_band.alt_closed ka z) as HA. fold T A1 in HA.
 pose proof (top_heights n z K) as HF. cbv zeta in HF. fold ka e C f T in HF.
 clear -Win HA HF Pw. lia.
Qed.
End lin3v17_lsize.

Module lin3v17_lopen.
(* A returning line needs only the kind and a height in this interval. *)
Import lin3e20_zone lin3e221_loop lin3e223_place lin3e93_sweep lin3i25_sizes lin3v17_lsize.
Local Open Scope nat_scope.
Definition handFacts n z k h y :=
 lin3f83_class.kinds8 k h /\ exists v,y=S v /\ handWin n z v.

Lemma hand_bounds n z v :
 let k:=level n in let C:=Pnx (upperP k) in let M:=k-6 in
 let f:=farX (lin3e226_space.exitSize n) C (k-4) in
 k=z+7 -> handWin n z v ->
 lin3e249_guard.scales5 f v /\ (p4 (S v+12)<=p4 (f-3))%Z /\
 2*rowP C (S (S M))+9<=2+v+f /\ 2+v+f+5<=rowP C (S (S (S M))).
Proof.
 intros k C M f K Win. unfold handWin in Win. cbv zeta in Win. fold k C in Win.
 replace (z+3) with (k-4) in Win by lia. fold f in Win.
 replace (S (S M)) with (k-4) by (unfold M;lia).
 change (rowP C (S (k-4))) with (Pnx (rowP C (k-4))).
 pose proof (top_is_row k z K) as Top. fold C in Top. rewrite <-Top.
 destruct (lin3v05_band.top_facts k z K) as (_ & HT & _ & _ & Hz & _).
 pose proof (top_heights n z K) as HF. cbv zeta in HF,HT. fold k C f in HF.
 split.
 - split;[unfold lin3e240_guard.scales4;lia|].
   pose proof (lin3f81_top.p4_mono (S (S (S (S (S v))))) f ltac:(lia)) as P.
   rewrite !lin3f77_gap.p4_next in P. clear -P. lia.
 - split;[apply lin3f81_top.p4_mono;lia|]. unfold Pnx. lia.
Qed.
End lin3v17_lopen.

Module lin3v19_floor.
Import lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e705_end lin3e137_cnt.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque rootDate upperP lastTurn.
Lemma floor_arith (p F C q c zz ut:Z) :
 (0<=zz -> 0<=ut -> 0<=q -> 0<=C -> 0<=p ->
 3*p+11=368*F -> 1024*(zz+1)<=F ->
 73983*(C-2)+2000*(2*(zz+7)+158)<=2000*p ->
 35991*(q+1)+1000*(2*(zz+7)+129)<1000*p -> 1000*p<=35992*(q+2)+1000*(2*(zz+7)+132) ->
 184*F<=6*c+3*(zz+4)+22 -> c<=2*ut+8*q+45 ->
 4*(F*p)+42*F+4*p+6<=ut*(2*p+5)+(q-C+1)*(8*p+19))%Z.
Proof.
 intros Z0 U0 Q0 C0 P0 HF FL RH TH TL CN CU.
 assert (H1:(11973*p-24000*zz-4400000<=863784*ut)%Z) by lia.
 assert (H2:(1999000*p-148000000*zz-21500000000<=2662796136*(q-C))%Z) by lia.
 assert (QC:(0<=q-C)%Z) by lia.
 assert (PZ:(376832*zz<=3*p)%Z) by lia.
 assert (PB:(125000<=p)%Z) by lia.
 clear RH TH TL CN CU.
 set (d:=q-C) in *.
 assert (M1:(11973*(p*p)-24000*(zz*p)-4400000*p<=863784*(ut*p))%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H1). lia. }
 assert (M2:(1999000*(p*p)-148000000*(zz*p)-21500000000*p<=2662796136*(d*p))%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H2). lia. }
 assert (M3:(376832*(zz*p)<=3*(p*p))%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 PZ). lia. }
 assert (M4:(368*(F*p)=3*(p*p)+11*p)%Z).
 { lia. }
 assert (M5:(125000*p<=p*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 PB). lia. }
 replace (ut*(2*p+5))%Z with (2*(ut*p)+5*ut)%Z by ring.
 replace ((d+1)*(8*p+19))%Z with (8*(d*p)+19*d+8*p+19)%Z by ring.
 clear H1 H2 PZ.
 revert M1 M2 M3 M4 M5 HF QC U0 P0 Z0. generalize (p*p)%Z,(zz*p)%Z,(ut*p)%Z,(d*p)%Z,(F*p)%Z. clear. intros. lia.
Qed.
Local Open Scope nat_scope.
Definition resOf n : nat :=
 lin3i25_sizes.farE (lin3e226_space.exitSize (S n)) (Pnx (lin3e223_place.upperP (level (S n)))) (level (S n)-4)+3.
Lemma res_band n : lin3i25_band.irrBand (S n) (resOf n).
Proof. unfold lin3i25_band.irrBand,resOf. apply le_n. Qed.
Local Transparent lin3e223_place.upperP.
Lemma base_floor n z hh :
 let k:=level n in let q:=lastTurn k in let T:=dP (lin3e584_row.profile k (S z)) in
 k=z+7 -> 2*hh<=8*q+42 ->
 2*T+32*4^(5+z)+4*P0K k+12<=lin3v19_hbot.baseH n hh.
Proof.
 intros k q T K Hh.
 pose proof (lin3v06_coarse.level_system n z K) as LS. cbv zeta in LS. fold k q in LS.
 destruct LS as (HF & FL & RH & _ & TH & TL & CN & _).
 destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & HT3 & _). cbv zeta in HT3. fold T in HT3.
 destruct (lin3v06_coarse.coarse_turn n z K) as (_ & Cq & _). fold k q in Cq.
 unfold lin3v19_hbot.baseH. cbv zeta. fold k q.
 set (ut:=lin3e705_end.turnsLeft (S n) hh).
 assert (CU:cntA (S n) false<=2*ut+8*q+45).
 { unfold ut,lin3e705_end.turnsLeft.
   assert (L2:lin3e705_end.leftCount (S n)<=2) by (unfold lin3e705_end.leftCount;destruct (Nat.even _);lia).
   pose proof (Nat.div_mod_eq (cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) 2) as DM.
   pose proof (Nat.mod_upper_bound (cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) 2 ltac:(lia)) as MU.
   lia. }
 pose proof (floor_arith (Z.of_nat (P0K k)) (Z.of_nat (4^(5+z))) (Z.of_nat (lin3e671_law.rootDate k)) (Z.of_nat q)
   (Z.of_nat (cntA (S n) false)) (Z.of_nat z) (Z.of_nat ut) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   HF FL RH TH TL CN ltac:(lia)) as FA.
 assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (EP:lin3e223_place.upperP k=8*P0K k+16) by (unfold lin3e223_place.upperP,Pnx,PK;lia).
 rewrite EK,EP.
 revert FA HT3 Cq. generalize (lin3e671_law.rootDate k),(4^(5+z)),(P0K k). clearbody ut q T. clear.
 intros C F p FA HT3 Cq.
 assert (exists d,q=C+d) as (d & ->) by (exists (q-C);lia).
 replace (S (C+d-C)) with (d+1) by lia.
 lia.
Qed.
End lin3v19_floor.

Module lin3x32_frame.
(* The line starts with the actual ending and height of its child. *)
Import Individual62.
Definition lineEntry (n z:nat) (dst:Q*tape) : Prop :=
 lin3f85_top.endStateM (S n) (lin3v17_lopen.handFacts (S n) (S z))
   (lin3v19_floor.resOf n) dst.
End lin3x32_frame.

Module lin3ex1_levels.
(* Entries and the four kinds of step within a cycle. *)
Import lin3r_rules.
Local Open Scope nat_scope.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Notation stepTo src P := (exists dst,src -[tm]->+ dst /\ P dst).
Definition entry (k:nat) (c:Q*tape) : Prop := lin3v05_end.entAt (k-4) (k-6) c.
Definition regular (k:nat) (c:Q*tape) : Prop := c0 -[tm]->+ c /\ entry k c.
Lemma shift8 k : 8<=k -> exists j,k=8+j. Proof. intro H. exists (k-8). lia. Qed.
(* The step at level k, by k mod 4.  0 (child): the level ends in the entry of a line level.  1 (line): given a run from a reachable child start to the line entry,
   both levels together take that child start to the next regular entry.  2 (pinch) and 3 (fold): from the regular entry to the regular entry of the next level. *)
Definition stepAt (k:nat) : Prop := match k mod 4 with
 | 0 => forall c,regular k c -> stepTo c (lineEntry (k-4) (k-7))
 | 1 => forall c d,c0 -[tm]->+ c -> c -[tm]->+ d -> lineEntry (k-5) (k-8) d -> stepTo c (regular (S k))
 | _ => forall c,regular k c -> stepTo c (regular (S k)) end.
End lin3ex1_levels.

Module lin3w32_cthree.
Import lin3e221_loop lin3e35_kap lin3e787_stop lin3e699_guard lin3e705_end lin3f01_guard lin3x04_exits.
Local Open Scope nat_scope.
Theorem three_exit n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossThree -> tailArith k q CrossThree -> 4<=turnsLeft (S n) (20+4*q) ->
 trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 Stop Ar U4.
 exact (kid_exit n CrossThree K7 K4 U4 (or_introl eq_refl) (fun s mm=>lin3v16_threes.three_price n q s mm (PeanoNat.Nat.lt_le_incl _ _ K7) eq_refl Stop)
   (fun R1 R2 g=>lin3v16_three.three_series n q g R1 R2 Stop Ar)).
Qed.
End lin3w32_cthree.

Module lin3zg_series.
(* the trail series after a fourth failure *)
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e92_inv lin3e700_space lin3e478_moves lin3e705_end lin3f11_walk
 lin3e699_pin lin3e705_gate.
Local Open Scope nat_scope.
Theorem fourth_series n q g :
 let k:=level n in let m:=S n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3e699_pin.fourthFailure k (20+8*(q+2)) (3+2*(q+2)) -> valOKh k (20+8*(q+2)+6) (2+S (S (3+2*(q+2)))) -> (L6K k<=g)%N ->
 seriesW k g (tailWait q) (tailSeed m+1) (turnsLeft m (tailPairs q))
   (trlO k (i0K k+(tailBase k q-2)) (tailWait q) g [] (plan k (tailOffset m) (turnsLeft m (tailPairs q)-1))) /\
 1<=tailWait q /\ 2*tailWait q+2*turnsLeft m (tailPairs q)<=cntA m false+2 /\
 1<=turnsLeft m (tailPairs q) /\
 4<=tailBase k q /\ firstIndex false (tailPairs q)=i0K k+tailBase k q /\ 2*tailPairs q+4<=cntA m false.
Proof.
 intros k m Room Count (_ & _ & _ & En & No) V Pay. assert (K:3<=k) by (unfold k,level;lia). destruct (lin3h96_even.unpaid k _ _ K En V No) as (Lo & Up).
 pose proof (lin3h96_even.stop_even n q 4 2 (tailWait q) (20+8*(q+2)+6) g Room Count ltac:(lia) ltac:(lia) ltac:(unfold tailWait;lia) ltac:(lia) ltac:(fold k;unfold tailWait;lia) ltac:(fold k;unfold tailWait;lia) Pay) as T.
 cbv zeta in T. fold k in T. pose proof (lin3h96_even.tail_index n q Room) as Ta. fold k in Ta. rewrite Ta in T. replace (18+4*q+4) with (tailPairs q) in T by (unfold tailPairs;lia).
 destruct T as (S1 & S2 & S3 & R). split;[exact S1|split;[unfold tailWait;lia|exact (conj S3 (conj S2 R))]].
Qed.
End lin3zg_series.

Module lin3xs8_series.
Import lin3e221_loop lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e700_space lin3e478_moves lin3e705_end lin3f11_walk lin3e705_gate
 lin3xs8_full.
Local Open Scope nat_scope.
Theorem full_series n q g :
 let k:=level n in let m:=S n in
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 mergeFull k (20+8*(q+2)) (3+2*(q+2)) -> (L6K k<=g)%N ->
 seriesW k g (tailWait q) (tailSeed m+1) (turnsLeft m (tailPairs q))
   (trlO k (i0K k+(tailBase k q-2)) (tailWait q) g [] (plan k (tailOffset m) (turnsLeft m (tailPairs q)-1))) /\
 1<=tailWait q /\ 2*tailWait q+2*turnsLeft m (tailPairs q)<=cntA m false+2 /\
 1<=turnsLeft m (tailPairs q) /\
 4<=tailBase k q /\ firstIndex false (tailPairs q)=i0K k+tailBase k q /\ 2*tailPairs q+4<=cntA m false.
Proof. intros k m Room Count (Lift & V & _). exact (lin3zg_series.fourth_series n q g Room Count Lift V). Qed.
End lin3xs8_series.

Module lin3w37_stop.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap
 lin3e700_space lin3e91_chain lin3e699_guard lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f02_child lin3e112_join lin3e659_bound lin3e716_iter
 lin3e504_hist lin3e716_rear lin3e93_sweep lin3v19_hbot lin3x04_pass.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Opaque rearAfter previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA.
Definition childSiteX n (TD:tailRel) U dst : Prop :=
 let m:=S n in let k:=level n in
 exists h a t g R,TD U h a t g R /\ (L6K k<=g)%N /\
 lin3f02_child.atChild m (Fb1R m) (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) dst.
Lemma four_turns n : let q:=lastTurn (level n) in 2*(18+4*q)+12<=cntA (S n) false ->
 turnsLeft (S n) (18+4*q)=turnsLeft (S n) (tailPairs q)+4 /\ 2*q+22<=P0K (level n).
Proof.
 intros q Rm. pose proof (lin3h96_series.count_smallO false n) as Cs.
 destruct (turns_spec (S n) (18+4*q) ltac:(lia)) as (_ & E1).
 destruct (turns_spec (S n) (tailPairs q) ltac:(unfold tailPairs;lia)) as (_ & E2).
 unfold tailPairs in *. lia.
Qed.
Theorem lift_read n u m base g Fb : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> 2*(18+4*q)+12<=cntA (S n) false -> 4<=turnsLeft (S n) (tailPairs q) -> lin3xf5_scan.lastFits (lowD k 3) (due k 0) (S q) ->
 rootDate k<=u -> u<q -> m<=P0K k -> lin3v13_root.ready k u m ->
 lin3xs8_band.fullFour k q -> (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 lin3zg_exit.reads k (turnsLeft (S n) (18+4*q)) (S (q-u)) (PK k+4) base (scE (S n) Fb)
  (incoming (S n) (tailSeed (S n)+1) (trlG k g (finalPlan n (tailPairs q))) (rearRuns n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear (lowD k 3) (due k 0) (S q) (wideMarker (lowD k 3) (due k 0) q) (rearAfter (lowD k 3) (due k 0) u m (S (q-u)) base)))) 0inf).
Proof.
 intros k q K7 K4 Rm U4 Ln Root Lt Mb Sw W Pay Cap. destruct (four_turns n Rm) as (E4 & Qs). fold k q in E4,Qs. assert (Tw:tailWait q=2*q+9) by (unfold tailWait;clear;lia).
 destruct (lin3xs8_series.full_series n q g (lin3e700_space.room_to_cross n ltac:(lia)) Rm
   (lin3xs8_band.chooses_full k q ltac:(lia) W) Pay) as (Ser & T1 & Sm & _ & A4 & Xa & N0).
 destruct (lin3xs8_wroute.kid_entered n (tailPairs q) (tailBase k q) (tailWait q) g
   (trailRuns (previousGaps k (S q)) (lin3e716_rear.putRear (lowD k 3) (due k 0) (S q) (wideMarker (lowD k 3) (due k 0) q) (rearAfter (lowD k 3) (due k 0) u m (S (q-u)) base))) Fb K7 K4 A4 Xa N0 Ser T1 U4 Sm Pay Cap)
   as (e0 & w & c & o1 & l1 & Run & Mg & _ & Sz & I). fold k in Mg,Sz.
 rewrite (proj1 (lin3i47_put.put_rear (lowD k 3) (due k 0) u m q base ltac:(clear - Lt;lia))) in I|-*. replace (S (S q)-u) with (S (S q-u)) in I|-* by (clear - Lt;lia).
 set (v:=turnsLeft (S n) (tailPairs q)) in *. rewrite E4,Tw in *.
 destruct (lin3zg_exit.exit_walk k (S q) u m v (PK k+5) base K7 ltac:(clear;lia) (or_introl U4) (turns_small n (tailPairs q)) ltac:(clear -Qs;lia) ltac:(clear -Lt;lia) Mb Root Sw Ln
   _ o1 l1 e0 w c (if lastSide false v then XK else XE) _ ltac:(right;destruct (lastSide false v);discriminate) Run ltac:(destruct (lastSide false v);exact Mg) ltac:(destruct (lastSide false v);discriminate) ltac:(clear -Sz Qs;destruct (lastSide false v);lia) I)
   as (e & y & o & l & Path & Rw & Y1 & Y2 & I3).
 assert (Ey:S (S q-u)*(upperP k+3)=S (q-u)*(upperP k+3)+(4*PK k+11)) by (replace (S (S q-u)) with (S (S (q-u))) by (clear - Lt;lia);rewrite (Nat.mul_succ_l (S (q-u)));unfold upperP,Pnx;lia).
 rewrite Ey in Y1,Y2. exists e,y,o,l. split;[exact Path|]. split;[exact Rw|]. rewrite Nat.mul_add_distr_r. split;[clear -Y1;lia|]. split;[clear -Y2;lia|exact I3].
Qed.
End lin3w37_stop.

Module lin3w01_gen.
Import lin3e221_loop lin3e699_guard lin3e137_cnt.
Local Open Scope nat_scope.
Local Opaque lastTurn.
Lemma trail_count n z : level n=z+7 -> 2*(18+4*lastTurn (level n))+12<=cntA (S n) false.
Proof. intro K. exact (proj2 (proj2 (lin3v06_coarse.coarse_turn n z K))). Qed.
End lin3w01_gen.

Module lin3w41_level.
Import lin3e221_loop lin3r_rules lin3e35_kap lin3e699_guard lin3e137_cnt lin3e705_end.
Local Open Scope nat_scope.
Local Opaque lastTurn cntA.
Lemma lift_sides n z : let k:=level n in let q:=lastTurn k in k=z+7 ->
 2*(18+4*q)+12<=cntA (S n) false /\ 4<=turnsLeft (S n) (lin3e705_gate.tailPairs q).
Proof.
 intros k q Ek.
 pose proof (lin3w01_gen.trail_count n z Ek) as Rm. fold k q in Rm.
 split;[exact Rm|].
 destruct (lin3v06_coarse.coarse_turn n z Ek) as (R4 & _). cbv zeta in R4. fold k q in R4.
 assert (Q:16<=4^(5+z)) by (change 16 with (4^2);apply Nat.pow_le_mono_r;lia).
 destruct (lin3e705_end.turns_spec (S n) (lin3e705_gate.tailPairs q) ltac:(clear -Rm;unfold lin3e705_gate.tailPairs;lia)) as (E1 & E2).
 unfold lin3e705_gate.tailPairs in *.
 assert (Lc:lin3e705_end.leftCount (S n)<=2) by (unfold lin3e705_end.leftCount;match goal with |- context [if ?b then _ else _] => destruct b end;lia).
 clear -R4 E2 Lc Q. lia.
Qed.
End lin3w41_level.

Module lin3x04_size.
Import lin3e41_tow lin3e221_loop lin3e20_zone lin3e699_guard lin3e671_law lin3e223_place lin3e35_kap lin3e705_end lin3e137_cnt.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation baseH := lin3v19_hbot.baseH.
Local Notation upperP := lin3e223_place.upperP.
Local Opaque rootDate lastTurn.
Lemma cap_arith36 (p F C q c zz ut:Z) :
 (0<=zz -> 0<=ut -> 0<=q -> 0<=C -> 0<=p -> C<=q ->
 3*p+11=368*F -> 1024*(zz+1)<=F ->
 2000*p<=73984*(C+1)+2000*(2*(zz+7)+171) ->
 35991*(q+1)+1000*(2*(zz+7)+129)<1000*p -> 1000*p<=35992*(q+2)+1000*(2*(zz+7)+132) ->
 6*c+3*(zz+4)+19<=184*F -> 2*ut+8*q+36<=c ->
 ut*(2*p+5)+(3*(q-C)+5)*(8*p+19)<=6*(F*p)+6*F)%Z.
Proof.
 intros Z0 U0 Q0 C0 P0 CQ HF FL RL TH TL CN CU.
 assert (H1:(863808*ut<=11976*p-23952*zz+3542328)%Z) by lia.
 assert (H2:(2662758144*(q-C)<=2002000*p-4004000*zz+2736958000)%Z) by lia.
 assert (QC:(0<=q-C)%Z) by lia.
 assert (PB:(125000<=p)%Z) by lia.
 clear RL TH TL CN CU.
 set (d:=q-C) in *.
 assert (M1:(863808*(ut*p)<=11976*(p*p)-23952*(zz*p)+3542328*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H1). lia. }
 assert (M2:(2662758144*(d*p)<=2002000*(p*p)-4004000*(zz*p)+2736958000*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 H2). lia. }
 assert (M3:(0<=zz*p)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (M4:(368*(F*p)=3*(p*p)+11*p)%Z).
 { lia. }
 assert (M5:(125000*p<=p*p)%Z).
 { pose proof (Z.mul_le_mono_nonneg_r _ _ p P0 PB). lia. }
 replace (ut*(2*p+5))%Z with (2*(ut*p)+5*ut)%Z by ring.
 replace ((3*d+5)*(8*p+19))%Z with (24*(d*p)+57*d+40*p+95)%Z by ring.
 revert M1 M2 M3 M4 M5 H1 H2 HF QC U0 P0 Z0. generalize (p*p)%Z,(zz*p)%Z,(ut*p)%Z,(d*p)%Z,(F*p)%Z. clear. intros. lia.
Qed.
Local Open Scope nat_scope.
Lemma base_cap36 n z hh :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let P:=upperP k in
 let T:=dP (profile k (S z)) in
 k=z+7 -> 8*q+36<=2*hh ->
 baseH n hh+2*((S (S q)-C)*(P+3))<=3*T.
Proof.
 intros k q C P T K Hh.
 pose proof (lin3v06_coarse.level_system n z K) as LS. cbv zeta in LS. fold k q C in LS.
 destruct LS as (HF & FL & _ & RL & TH & TL & _ & CN).
 destruct (lin3v05_band.top_facts k z K) as (_ & _ & HT2 & _). cbv zeta in HT2. fold T in HT2.
 destruct (lin3v06_coarse.coarse_turn n z K) as (_ & Cq & Cnt). fold k q C in Cq,Cnt.
 unfold lin3v19_hbot.baseH. cbv zeta. fold k q C P.
 set (ut:=lin3e705_end.turnsLeft (S n) hh).
 assert (CU:2*ut+8*q+36<=cntA (S n) false).
 { unfold ut,lin3e705_end.turnsLeft.
   pose proof (Nat.div_mod_eq (cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) 2) as DM.
   revert DM. generalize ((cntA (S n) false-2*hh-lin3e705_end.leftCount (S n))/2),
     ((cntA (S n) false-2*hh-lin3e705_end.leftCount (S n)) mod 2). intros a b DM. lia. }
 pose proof (cap_arith36 (Z.of_nat (P0K k)) (Z.of_nat (4^(5+z))) (Z.of_nat C) (Z.of_nat q)
   (Z.of_nat (cntA (S n) false)) (Z.of_nat z) (Z.of_nat ut) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(lia) HF FL RL TH TL CN ltac:(lia)) as FA.
 assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 rewrite EK,EP.
 revert FA HT2 Cq. generalize (4^(5+z)),(P0K k). clearbody ut q T C. clear.
 intros F p FA HT2 Cq.
 assert (exists d,q=C+d) as (d & ->) by (exists (q-C);lia).
 replace (S (C+d-C)) with (d+1) by lia. replace (S (S (C+d))-C) with (d+2) by lia.
 replace (Z.of_nat (C+d)-Z.of_nat C)%Z with (Z.of_nat d) in FA by lia.
 assert (E:ut*(2*p+2+3)+(d+1)*(8*p+16+3)+2*((d+2)*(8*p+16+3))=ut*(2*p+5)+(3*d+5)*(8*p+19)) by ring.
 rewrite E. clear E.
 replace (F*(2*p+2)) with (2*(F*p)+2*F) in HT2 by ring. lia.
Qed.
End lin3x04_size.

Module lin3x04_step.
Import lin3r_rules lin3e35_kap lin3e707_token.
Local Open Scope nat_scope.
Lemma pk_big k : 7<=k -> 422<=PK k.
Proof. intro K. destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _). unfold PK. lia. Qed.
End lin3x04_step.

Module lin3y03_kid.
Import lin3r_rules lin3y03_num lin3w48_fast.
Local Open Scope nat_scope.
Definition hhOf (s:stopKind) (q:nat) : nat := match s with Two => 19+4*q | Three | Full => 20+4*q | Four => 21+4*q | One => 18+4*q end.
Definition cbOf (s:stopKind) (b:nat) : nat := match s with Two => 2*b+4 | Three | Full => 3*b+8 | Four => 4*b+9 | One => b+4 end.
End lin3y03_kid.

Module lin3ex4_kid.
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e699_guard lin3w48_fast.
Local Open Scope nat_scope.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lastTurn PK.
Lemma size_ok k s : 7<=k -> 33<=cbOf s (PK k)<=4*PK k+9 /\ 8*lastTurn k+36<=2*hhOf s (lastTurn k)<=8*lastTurn k+42.
Proof. intro K. pose proof (lin3x04_step.pk_big k K) as B. destruct s;cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf];(split;[clear -B;lia|clear;lia]). Qed.
Lemma guard_of n mode : let k:=level n in let q:=lastTurn k in 7<=k -> lin3e787_stop.chooseStop k q=mode -> lin3f01_guard.tailArith k q mode ->
 lin3f03_guard.tailFour k q mode -> lin3f01_site.tailGuard n q mode.
Proof. intros k q K Cs _ F. pose proof (lin3f03_guard.last_four n (PeanoNat.Nat.lt_le_incl _ _ K)) as G. cbv zeta in G. fold k q in G. rewrite Cs in G. exact (G F). Qed.
End lin3ex4_kid.

Module lin3w60_step.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e35_kap lin3e705_end lin3e137_cnt lin3e705_gate.
Local Open Scope nat_scope.
Local Opaque lastTurn.
Definition uS n : nat := turnsLeft (S n) (lin3e705_gate.tailPairs (lastTurn (level n))).
Lemma uS_uT n z : level n=z+7 -> lin3v08_fold.uT n=uS n+2.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (_ & _ & R). cbv zeta in R.
 assert (L:leftCount (S n)<=2) by (unfold leftCount;destruct (Nat.even _);lia).
 unfold lin3v08_fold.uT,uS,turnsLeft,lin3e705_gate.tailPairs.
 revert R L. generalize (lastTurn (level n)) (cntA (S n) false) (leftCount (S n)). intros q c l R L.
 replace (c-2*(18+4*q+2)-l) with ((c-2*(18+4*S q)-l)+2*2) by lia.
 rewrite Nat.div_add by lia. reflexivity.
Qed.
Lemma uS_four n z : level n=z+7 -> 4<=uS n.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (Nat.pow_nonzero 4 (5+z) ltac:(lia)) as P0.
 unfold uS,turnsLeft,leftCount,lin3e705_gate.tailPairs.
 revert R4 P0. generalize (4^(5+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 P0.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even c);lia.
Qed.
End lin3w60_step.

Module lin3x01_last.
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e705_end lin3e137_cnt lin3e705_gate.
Local Open Scope nat_scope.
Local Notation uWide := lin3v16_mfour.uWide.
Local Opaque lastTurn.
Lemma wide_turns n z : level n=z+7 -> 4^(5+z)<=uWide n /\ uWide n<=16*4^(5+z).
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (lin3v06_coarse.level_system n z K) as S. cbv zeta in S. destruct S as (_ & Z & _ & _ & _ & _ & _ & C2).
 unfold lin3v16_mfour.uWide,lin3e705_gate.tailPairs,turnsLeft,leftCount.
 revert R4 Z C2. generalize (4^(5+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 Z C2.
 destruct (Nat.even c);
  (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
     pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2),(w mod 2) end);
  intros a b E1 E2;split;lia.
Qed.
End lin3x01_last.

Module lin3x75_band.
Import lin3e83_law lin3e227_relay lin3e308_gate lin3e308_test lin3e221_loop lin3e368_origin lin3e787_stop lin3h05_origin lin3h92_meter.
Local Open Scope Z_scope.
Local Opaque pK lastTurnL.
Theorem line_one_refused n :
 let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (7<=k)%nat -> (first_dateO true k<=Q)%nat -> 2^pK k<=5*y ->
 ~lin3e221_blocks.enables k (nextEight (indexO true Q+8)) (twoExtra (S (S (countO true Q)))).
Proof.
 intros k Q y K FD B.
 pose proof (lin3v20_tail4.large_line true n Q FD) as Lg. fold k in Lg.
 set (i:=nextEight (indexO true Q+8)) in *. set (t:=twoExtra (S (S (countO true Q)))) in *.
 assert (Ei:i=(17+8*(Q+2))%nat) by (unfold i,nextEight,indexO;cbn [origin];clear;lia).
 assert (Et:t=(2+2*(Q+2))%nat) by (unfold t,twoExtra,countO;cbn [origin];clear;lia).
 pose proof (four_valid _ _ _ Lg) as Vd.
 assert (U:amount k i t=y) by (rewrite Ei,Et;exact (meter_formulaL k (Q+2))).
 rewrite crossing_amount by (try (clear - K;lia);apply Vd;clear;lia). rewrite U. clear - B. generalize dependent (2^pK k). intros. lia.
Qed.
End lin3x75_band.

Module lin3x75_pass.
Import lin3e221_loop lin3r_rules lin3e137_cnt lin3e221_blocks lin3e308_test lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3f01_enter
 lin3e227_relay lin3h05_origin lin3h94_tail lin3e223_cycle.
Local Open Scope nat_scope.
Definition leanGap ka i t (g:N) : N := Z.to_N (Z.of_N g-4*((tokJ ka (i+2) (t+2)-14)/3)-12).
Lemma price_one o n Q :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) -> ~enables ka j d ->
 expOK i (2+d) /\ (2^pK ka<=1280*Yq ka i (2+d))%Z.
Proof.
 cbv zeta. intros L _ _ Bad. set (d:=twoExtra _) in *.
 destruct (lin3h96_stop.stop_index o n Q 0 _ d L (eq_sym (Nat.add_0_r _)) ltac:(fold d;lia) ltac:(fold d;lia)) as (K & _ & _ & Ei & _ & Lg & Ex).
 fold d in Lg. rewrite Nat.add_0_r in Ei. rewrite <-Ei in Bad,Lg.
 refine (conj Ex (lin3f01_enter.cross_fail _ _ _ K _ Ex Bad)). apply (lin3e308_test.four_valid _ _ _ Lg). lia.
Qed.
End lin3x75_pass.

Module lin3xe9_pass.
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3e699_guard lin3e671_law lin3e35_kap lin3e504_hist lin3e91_chain.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Opaque wideMarker rootDate lastTurn.
Local Notation mP n := (lin3i08_pass.startMeter (S n) (Fb1R (S n))).
Local Notation mF n := (lin3e395_band.initial_width (S n) (Fb1R (S n))).
(* The root row's facts at the date after the last turn, for every root class. *)
Theorem last_rows k : let C:=rootDate k in let q:=lastTurn k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 6<=k -> C<q ->
 lin3e664_solid.intact d r (S q) h /\ lin3e716_iter.canKeep d r (S q) h.
Proof.
 intros C q d r h K L. destruct (lin3e669_origin.bottom_ready k (lin3r_rules.le_4_6 _ K)) as [V A]. pose proof (lin3e671_law.root_date k (lin3r_rules.le_4_6 _ K)) as F. fold C in F.
 destruct (lin3e696_rise.root_next k C (lin3r_rules.le_4_6 _ K) F) as [W H].
 assert (M:lin3e259_index.markerAt 2 C<=S C) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
 pose proof (lin3e716_iter.keep_later d r (S C) (lin3e259_index.markerAt 2 C) 0 V eq_refl A (lin3e669_align.bottom_long k C (S C) (lin3r_rules.le_4_6 _ K) F ltac:(lia)) M W H
   (lin3e696_return.root_later k C (lin3r_rules.le_4_6 _ K) F) (S (q-S C))) as Y.
 cbn [lin3e716_iter.savedCount] in Y. replace (S C+S (q-S C)) with (S q) in Y by lia. replace (S C+(q-S C)) with q in Y by lia. fold h in Y.
 exact (conj (proj1 (proj2 (lin3e664_prefix.usable d r q V))) Y).
Qed.
Definition capOf n : Z := if Nat.eqb (level n mod 4) 2 then mP n else mF n.
Definition headOf n : nat := let k:=level n in if Nat.eqb (k mod 4) 2 then lin3e456_mar.sweep_size (S n)+PK k+3 else PK k+4.
Lemma head_bounds n : let k:=level n in PK k+3<=headOf n<=lin3e456_mar.sweep_size (S n)+PK k+4.
Proof. intro k. unfold headOf. cbv zeta. fold k. destruct (Nat.eqb _ _);lia. Qed.
Definition qeLift n : nat := headOf n+lin3v16_mfour.uWide n*(PK (level n)+3)+tailWait (lastTurn (level n)).
(* The lifted trail on both regular routes: the front stands before the rear with some residue. *)

Section Zero.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Lemma cap_zero : lin3v14_face.capF n (S z) (capOf n).
Proof.
 assert (N4:2<=n) by (clear - Kz Z1;unfold level in Kz;lia). unfold capOf. destruct Rt as [M|M];rewrite M;cbn [Nat.eqb].
 - exact (lin3ex4_pass.cap_pinch n0 (S z) M N4).
 - exact (lin3ex4_pass.cap_fold n0 (S z) M N4).
Qed.
End Zero.
End lin3xe9_pass.

Module lin3xf1_pass.
(* For a late fourth merge the visit count is S (S q) on both pinch and fold.
   bOf and frLift give the front, and size_lift gives its size whether or not marker zero survives. *)
Import lin3e221_loop lin3r_rules lin3e699_guard lin3e35_kap lin3e705_end.
Local Open Scope nat_scope.
Local Notation capOf := lin3xe9_pass.capOf.
Local Notation qeLift := lin3xe9_pass.qeLift.
Local Notation uWide := lin3v16_mfour.uWide.
Local Opaque lastTurn.
Definition bOf n : bool := if Nat.eqb (level n mod 4) 2 then negb (Nat.even (uWide n)) else Nat.even (uWide n).
Definition frLift n : lin3f27_link.front := lin3i39_rows.entryFront (bOf n).
Section Stop.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Theorem size_lift : lin3ex4_pass.sizeP n z (capOf n) (frLift n) (qeLift n) (18+4*q+4).
Proof.
 assert (Eu:turnsLeft (S n) (18+4*q+4)=uWide n).
 { unfold lin3v16_mfour.uWide,lin3e705_gate.tailPairs. f_equal. clear. lia. }
 pose proof (lin3xe9_pass.head_bounds n) as Eh. cbv zeta in Eh.
 unfold lin3ex4_pass.sizeP,lin3ex4_pass.sizeAt. cbv zeta. rewrite Eu.
 split;[unfold frLift,lin3i39_rows.entryFront;destruct (bOf n);discriminate|]. split;[clear;lia|].
 unfold lin3xe9_pass.qeLift,lin3e705_gate.tailWait. generalize dependent (uWide n*(PK k+3)). intros uX.
 split;[clear - Eh;lia|].
 exact (lin3xe9_pass.cap_zero n0 z Kz Z1 Rt).
Qed.
End Stop.
End lin3xf1_pass.

Module lin3xi9_pass.
(* the size qe of a pass and the gaps saved at the last turn stay below the train limit *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3e699_guard lin3e223_place lin3e35_kap lin3e504_hist.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Opaque wideMarker lastTurn upperP.
Lemma size_room n z M fr qe h : let k:=level n in let q:=lastTurn k in k=z+7 -> lin3ex4_pass.sizeP n z M fr qe h ->
 qe+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k).
Proof.
 intros k q Kz (_ & Hh & (W1 & W2) & _). pose proof (lin3w16_fold.mark_room n (S z) qe h _ (eq_trans Kz (Nat.add_succ_r z 6)) (conj (le_n _) (le_S _ _ (le_n _))) Hh W1 W2) as X. fold k q in X. lia.
Qed.
End lin3xi9_pass.

Module lin3xp0_stop.
(* The condition for CrossThree with a lean head over the whole lean range 15/4 < R <= 5 (X = 2^pK, y = measured k q, R = X/(256*1021 y)).
   The stop law: lin3xs4_more.strip_stop. *)
Import lin3r_rules lin3e699_guard lin3e83_law lin3e35_kap lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lastTurn.
Definition threeWideP (k:nat) : Prop := let q:=lastTurn k in
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree /\ (15*256*1021*lin3e699_pin.measured k q<4*2^pK k)%Z.
End lin3xp0_stop.

Module lin3xs4_kid.
(* The child level (0 mod 4): the size pair (hh,cb) of the stop (sizes), and what a level needs of the child's site (lineStep). *)
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e699_guard lin3w48_fast lin3ex4_kid.
Local Open Scope nat_scope.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Opaque lastTurn PK.
Definition sizes n hh cb : Prop := 33<=cb<=4*PK (level n)+9 /\ 8*lastTurn (level n)+36<=2*hh<=8*lastTurn (level n)+42.
Definition lineStep n z (src:Q*tape) : Prop := exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
(* The stops. *)
Lemma sizes_of n s : 7<=level n -> sizes n (hhOf s (lastTurn (level n))) (cbOf s (PK (level n))).
Proof. exact (fun K=>size_ok (level n) s K). Qed.
End lin3xs4_kid.

Module lin3xs4_more.
(* The stop passes beyond the basic ones of lin3ex4_pass, each for any rear, in the form StopOK. *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3e699_guard lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop
 lin3e504_hist lin3e91_chain lin3e700_space lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation onePass := lin3xs4_stop.onePass.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation sizeP := lin3ex4_pass.sizeP.
Local Notation tailSite := lin3f01_site.tailSite.
Local Opaque wideMarker upperP lastTurn.
Theorem ok_one n z M fr qe h : onePass n M fr qe -> sizeP n z M fr qe h -> StopOK n z (S (lastTurn (level n))).
Proof. intros P Sz. exists M,fr,qe,h. split;[left;split;[reflexivity|exact P]|exact Sz]. Qed.

Lemma one_siteO n rear c : let k:=level n in let q:=lastTurn k in 6<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne ->
 siteR n rear c -> exists dst,c -[tm]->* dst /\ tailSite n q rear lin3e787_stop.CrossOne dst.
Proof.
 intros k q K Stop (Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3f01_site.tail_one_any n q _ c (lin3e700_space.room_to_cross n K) Test Site).
Qed.

Lemma three_siteO n rear c : let k:=level n in let q:=lastTurn k in 6<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree ->
   lin3f01_site.threeRoom n q ->
 siteR n rear c -> exists dst,c -[tm]->* dst /\ tailSite n q rear lin3e787_stop.CrossThree dst.
Proof.
 intros k q K Stop Rm (Test & Site). fold k q in Test,Site. rewrite Stop in Test,Site.
 exact (lin3f01_site.tail_three_strip n q _ c (lin3e700_space.room_to_cross n K) Test Rm Site).
Qed.

(* CrossThree with a lean unit in the last gap, for any regular route *)
Import lin3xt6_core lin3xt6_route lin3xt6_reg.
Theorem lean_stop n RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in 6<=k -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q ->
 chooseStop k q=lin3e787_stop.CrossThree -> lin3xp0_read.leanBandX n ->
 lin3xs4_stop.stopW n RT 2 (2*PK k+14)+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k) ->
 lin3ex4_pass.readR n lin3e787_stop.CrossThree (M (Fb1R (S n))) lin3f27_link.F1 (lin3xs4_stop.stopW n RT 2 (2*PK k+14)).
Proof.
 intros RG k q K J0 Stop (Gd & Lh & Lr) Lim. pose proof RG as [Er Ex Ld]. pose proof (lin3e787_stop.stop_exact k q K eq_refl) as Test. rewrite Stop in Test.
 destruct (lin3xs4_stop.reg_size n RT K J0) as (_ & T7 & W8). fold k in W8.
 unfold lin3ex4_pass.readR. cbv zeta. intros rear src (h & a & t & g & R & TD & Pay & At).
 destruct (lin3xt6_three.three_exit_at n RT q rear h a t g R (Fb1R (S n)) (lin3i09_gate.gates_last k K) Test Stop Gd Lh Lr (lin3e700_space.room_to_cross n K)
   (lin3f01_site.last_room n K) (lin3xs4_stop.reg_turns n K 2 ltac:(clear;lia)) TD Pay) as (-> & -> & L).
 apply Ld in L. destruct (L src At) as (mid & Run & Me). unfold lin3xt6_three.outP,lin3xt6_three.outW in Me. rewrite Er,Ex in Me. fold k in Me.
 change (lin3h94_tail.tailSeedO false (S n)) with (lin3e705_end.tailSeed (S n)) in Me.
 match type of Me with context[lin3e714_reserve.margin _ _ _ _ ?x _ _] =>replace x with (lin3xs4_stop.stopW n RT 2 (2*PK k+14)) in Me
   by (unfold lin3xs4_stop.stopW;fold k q;clear - T7 W8;lia) end.
 exact (lin3xs4_stop.reg_gaps n RT M K J0 (Some true) 3 2 (2*PK k+14) rear src mid Lim ltac:(clear;lia) ltac:(clear;lia) (or_introl eq_refl) Run Me).
Qed.
Theorem strip_stop n0 z : let n:=S n0 in let k:=level n in let q:=lastTurn k in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3xp0_stop.threeWideP k -> exists M fr qe h,onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k q Kz Z1 P64 R (St & Ed). fold q in St,Ed. assert (K:6<=k) by (clear - Kz;lia).
 destruct (lin3xs4_stop.regular_route n0 (S z) (eq_trans Kz (Nat.add_succ_r z 6)) R) as (RT & M & RG & Sz). pose proof (lin3v08_fold.pk_low n) as P. fold k in P.
 destruct (Sz lin3f27_link.F1 2 (2*PK k+14) ltac:(discriminate) ltac:(clear;lia) ltac:(fold n k;clear - P;lia)) as (S & Lim).
 pose proof (lin3xp0_read.lean_strip n K St Ed) as Lb. do 4 eexists. split;[|exact S]. unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site.
 destruct (three_siteO n rear c K St (proj1 Lb) Site) as (c1 & R0 & Ts).
 destruct (lean_stop n RT M RG K (lin3w23_marker.last_marker k K P64) St Lb Lim rear c1 Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
End lin3xs4_more.

Module lin3xs8_enter.
(* The full MergeFour merge on the pinch: the pass from the site to the next level's shape (full_pinch_pass). *)
Import lin3e221_loop lin3r_rules lin3e37_lean lin3e137_cnt lin3e35_kap lin3e96_ind lin3e707_train lin3e93_sweep lin3e223_place lin3e456_mar lin3e705_end
 lin3f01_trail lin3e700_space lin3e705_gate lin3xs8_full lin3xs8_series.
Local Open Scope nat_scope.
Theorem full_pinch_pass n q Fb g R src :
 let m:=S n in let k:=level n in let u:=turnsLeft m (tailPairs q) in
 let b:=negb (Nat.even u) in
 Nat.even m=false -> leftCount m=2 ->
 partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lin3xs8_full.mergeFull k (20+8*(q+2)) (3+2*(q+2)) -> 4<=u ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 tailAt n (Lres m Fb) (tailPairs q) (tailBase k q) (tailWait q) g R src ->
 exists dst qe c,src -[tm]->+ dst /\
  qe=sweep_size m+PK k+3+u*(PK k+3)+tailWait q /\
  64<=qe<=lin3e707_train.ceiling k /\
  (b=false -> c=lin3e105_skel.rN g) /\
  (c=lin3e105_skel.rN g \/ c=4+lin3e105_skel.rN g mod 2) /\
  lin3i44_pass.enteredM (lin3i08_pass.startMeter m Fb) m b qe c R dst.
Proof.
 intros m k u b Ev Two Room Room2 Lift U4 Pay Cap Start.
 destruct (lin3xs8_series.full_series n q g Room Room2 Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
 destruct (lin3zg_pinch.met_pinch n _ _ _ Fb g R src Ev Two (conj Ser (conj U1 (conj Sm (conj A4 (conj Xa N))))) U4 Pay Cap Start)
   as (dst & qe & c & Run & Eq & (Lo & Hi) & Rest).
 exists dst,qe,c. split;[exact Run|]. split;[exact Eq|]. split;[|exact Rest].
 split;[exact Lo|exact (Nat.le_trans _ _ _ (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (Nat.le_add_r _ _)) Hi)].
Qed.
End lin3xs8_enter.

Module lin3xs8_fee.
(* the fee cap of the root row for crossing ratio at least 6. *)
Import lin3e699_pin lin3e27_geo lin3e38_sz lin3e38_k2 lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e555_order lin3e573_order
 lin3e669_origin lin3e699_guard lin3e93_sweep lin3i04_start lin3e309_factors lin3w13_rootg.
Local Open Scope Z_scope.
Local Opaque base_power kap2K pK N1 N2 lin3h15_e504_hist.due upperP lowD tollL.
Definition fee_ok6 (e:Z) : bool := (lam2+256)*lin3i04_start.N1<=?256*(lin3i04_start.N2*(e*(1021*256*1021)*lam2))*lam2.
Lemma fee_const6 : fee_ok6 6=true. Proof. vm_compute. reflexivity. Qed.
Lemma fee_alg6 l y n1 n2 e g b : 0<l -> 0<=y -> 0<=n1 -> 0<=n2 -> 0<=e -> l<=g -> (l+256)*n1<=256*(n2*(e*l))*l -> e*(l*g*y)<=b -> (g+256)*y*n1<=256*(n2*b).
Proof.
 intros L Y A B E G H T.
 assert (S1:256*n1*l<=256*n1*g) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S2:l*((g+256)*n1)<=g*((l+256)*n1)) by lia.
 assert (S3:g*((l+256)*n1)<=g*(256*(n2*(e*l))*l)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S4:(g+256)*n1<=256*(n2*(e*l))*g).
 { apply (Z.mul_le_mono_pos_l _ _ l L). refine (Z.le_trans _ _ _ S2 (Z.le_trans _ _ _ S3 _)). apply Z.eq_le_incl. ring. }
 refine (Z.le_trans _ (256*(n2*(e*(l*g*y))) ) _ _ _).
 - replace ((g+256)*y*n1) with (y*((g+256)*n1)) by ring. replace (256*(n2*(e*(l*g*y)))) with (y*(256*(n2*(e*l))*g)) by ring.
   apply Z.mul_le_mono_nonneg_l;assumption.
 - apply Z.mul_le_mono_nonneg_l;[discriminate|]. apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
Local Transparent tollL.
Theorem fee_cap6 k : (6<=k)%nat -> 64<=pK k -> 6*(1021*256*1021*lin3e699_pin.measured k (lastTurn k))<=2^pK k ->
 valueAt (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0-tollL (upperP k)<=64*p4 (upperP k).
Proof.
 intros K P B.
 assert (H:(1*gainAt lam2 (S (lastTurn k)) 0+256)*Yq k 20 5*N1<=256*(N2*base_power k)).
 { rewrite bp_form,Z.mul_1_l.
   unfold lin3e555_order.gainAt. rewrite Nat.sub_0_r. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
   set (q:=lastTurn k) in *. clearbody q.
   assert (L0:0<lam2) by (vm_compute;reflexivity).
   assert (Yp:0<Yq k 20 5) by exact (yq_pos k (lin3r_rules.le_4_6 _ K)).
   assert (G:lam2<=lam2^Z.of_nat (S q)).
   { rewrite <-(Z.pow_1_r lam2) at 1. apply Z.pow_le_mono_r;[exact L0|lia]. }
   assert (E:lam2^Z.of_nat (q+2)=lam2*lam2^Z.of_nat (S q)).
   { replace (Z.of_nat (q+2)) with (Z.succ (Z.of_nat (S q))) by lia. apply Z.pow_succ_r. lia. }
   unfold lin3e699_pin.measured in B. rewrite E in B.
   apply (fee_alg6 lam2 (Yq k 20 5) N1 N2 (6*(1021*256*1021)) _ _ L0 (Z.lt_le_incl _ _ Yp) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate) ltac:(discriminate) G).
   - apply Z.leb_le. exact fee_const6.
   - refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) B). ring. }
 pose proof (lin3w22_mid.part_mass k _ 1 256 (lin3r_rules.le_4_6 _ K) P (lin3w22_mid.gain_nn _ _) ltac:(lia) ltac:(lia) H) as M. rewrite Z.mul_1_l in M.
 destruct (bottom_ready k (lin3r_rules.le_4_6 _ K)) as [V R]. destruct V as (D & _).
 pose proof (mass_mark (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0 D ltac:(lia)) as E. rewrite cap_row,mass_row,lam_row in E.
 rewrite <-E in M. clear E H.
 pose proof (kap_tiny k (lin3r_rules.le_4_6 _ K)) as A. rewrite limit_form in A,M. pose proof (kap_nn k (lin3r_rules.le_4_6 _ K)) as Kn.
 pose proof (lin3w22_mid.upper_big k (lin3r_rules.le_4_6 _ K)) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 change (2^20) with 1048576 in Big. rewrite m2_form in A,M.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as Dv.
 pose proof (reg_row k (lin3r_rules.le_4_6 _ K)) as Rg.
 assert (Tl:3*tollL (upperP k)=32*4^Z.of_nat (upperP k)-9*Z.of_nat (upperP k)-20).
 { unfold tollL. rewrite (lin3e38_sz.UK_R _ Rg). pose proof (lin3e38_sz.L_A _ Rg) as LA. lia. }
 rewrite p4_eq.
 revert A Kn M Dv Big Na Tl. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k))
  (valueAt (lowD k 3) (due k 0%nat) (S (lastTurn k)) 0) (tollL (upperP k)). clear. intros. lia.
Qed.
End lin3xs8_fee.

Module lin3xs8_walk.
(* the walk after the full fourth merge. *)
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e223_place lin3e526_path lin3e672_lean lin3e540_touch lin3e502_date lin3e700_space lin3e96_ind
 lin3e221_blocks lin3e368_origin lin3e137_cnt lin3e36_res lin3e92_inv lin3e704_hidden lin3e705_gate lin3e37_lean lin3e710_exact lin3e703_open lin3xs8_full
 lin3xs8_cap lin3xs8_rise.
Local Open Scope nat_scope.
Local Opaque upperP.
Theorem walk_full_gap n Fb q R z c T post :
 let k:=level n in
 partialSpace n q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 upperArrivalW n Fb (S q) (denZ (upperP k) z R) c ->
 walks (upperP k) (atDate k (S q)) z R post T ->
 let g:=externalGap k q in
 (L6K k<=g)%N /\ (15*(Z.of_N g-4)=tokenPrice k q)%Z /\
 exists dst,c -[tm]->+ dst /\ readyWith n Fb q g (runsZ (upperP k) post T) dst.
Proof.
 intros k (L & Count & F) Lift (Gt & _ & s & x & Y & P & J & _ & U & ->) W g.
 pose proof Lift as ((A & B & C & D & _) & V & _).
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (token_value _ _ _ _ _ _ P) as Z. fold k in Z.
 destruct (base_child _ _ _ K (proj1 Gt)) as (Pp & Mm). rewrite Pp,Mm in Z.
 assert (Pay:(L6K k<=bigToken s x-2)%N).
 { replace (20+8*S q+8) with (20+8*(q+2)) in P by lia. replace (S (S (3+2*S q))) with (3+2*(q+2)) in P by lia.
   exact (proj1 (full_cap k _ _ s x K Lift P)). }
 change (15*(Z.of_N (bigToken s x)-6)=tokenPrice k q)%Z in Z.
 assert (M:(2<=bigToken s x)%N) by (unfold bigToken;lia).
 assert (Exact:g=(bigToken s x-2)%N).
 { unfold g,externalGap. apply N2Z.inj. rewrite Z2N.id by lia. lia. }
 rewrite Exact. split;[exact Pay|].
 split;[(clear - M Z k;lia)|].
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in U;lia)).
 rewrite N2Z.id in W.
 destruct (W (lin3e526_path.freeLeft n Fb (S q))) as (Bs & b & R0 & Run & Ge & B2 & Gap).
 eexists. split;[exact Run|].
 unfold readyWith,tailBase,tailPairs,tailWait. fold k.
 set (h:=18+4*q) in *. set (a:=pairBase k false h+10) in *.
 set (i:=20+8*(q+2)+6) in *. set (t:=S (S (3+2*(q+2)))) in *.
 assert (E:i0K k+(a-2)=i).
 { unfold a,pairBase,firstIndex,origin,h,i,i0K. fold k in L. apply correct_date in L.
   pose proof (Nat.Div0.mul_div_le k 2). clear - H K L k;lia. }
 assert (V1:valOKh k i (t+1)) by (unfold valOKh in *;lia).
 pose proof (proj2 (enable_down k i t (t+1) K D ltac:(unfold t;(clear - E a h i k;lia)))) as Cap.
 pose proof (hidden_trail k a a t (bigToken s x-2)%N (runsZ (upperP k) post T)
    (restAt k false (cntA (S n) false) (18+4*S q) (Lres (S n) Fb)) Bs b R0
    K F ltac:(unfold a;lia) ltac:(unfold t;lia)) as End.
 cbv zeta in End. rewrite E in End. specialize (End V1 Cap Ge B2 Gap).
 rewrite (lin3e526_path.regular_left n Fb (S q) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r q))). fold k.
 replace (20+8*S q+8+6) with i by (unfold i;lia).
 replace (S (S (S (S (3+2*S q))))) with t by (unfold t;lia).
 exact End.
Qed.
End lin3xs8_walk.

Module lin3xs8_tail.
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e20_zone lin3e672_lean lin3e540_touch lin3e712_rest lin3e37_lean lin3e137_cnt lin3e223_place lin3e368_origin
 lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e96_ind lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter lin3f01_site
 lin3e710_exact lin3e705_gate lin3e308_gate lin3xs8_full lin3xs8_rise lin3xs8_walk.
Local Open Scope nat_scope.
Local Opaque upperP previousGaps trailIndex tailAt.
Theorem full_tail n q R z c T post :
 let k:=level n in let l:=Lres (S n) (Fb1R (S n)) in
 partialSpace n q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 2*(18+4*q)+12<=cntA (S n) false ->
 upperArrivalW n (Fb1R (S n)) (S q) (denZ (upperP k) z R) c ->
 walks (upperP k) (atDate k (S q)) z R post T ->
 let g:=externalGap k q in
 (L6K k<=g)%N /\ (15*(Z.of_N g-4)=tokenPrice k q)%Z /\
 exists dst,c -[tm]->+ dst /\
 tailAt n l (tailPairs q) (tailBase k q) (tailWait q) g (runsZ (upperP k) post T) dst.
Proof.
 intros k l Room Lift Count Up W g.
 destruct (walk_full_gap n (Fb1R (S n)) q R z c T post Room Lift Up W) as (Pay & Ex & mid & Run & Ready).
 fold k g in Pay,Ex,Ready.
 split;[exact Pay|]. split;[exact Ex|].
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & _).
 fold k in K,J,E,I0,F.
 destruct (index_facts k (18+4*q) 4 I0) as (_ & A4 & X & Ei & Ea).
 destruct Lift as ((_ & _ & _ & _ & NoPay) & V & _).
 unfold readyWith in Ready. fold k in Ready.
 unfold tailPairs,tailBase,tailWait in *.
 replace (18+4*S q) with (18+4*q+4) in * by lia.
 set (h:=18+4*q+4) in *. set (a:=pairBase k false (18+4*q)+10) in *.
 set (t:=S (S (3+2*(q+2)))) in *.
 assert (Ea':trailIndex k h=a) by (unfold a;lia).
 rewrite Ea' in A4,X,Ei.
 assert (Ej:i0K k+(a-2)=20+8*(q+2)+6) by lia.
 assert (Exp:expOK (i0K k+(a-2)) (2+t)).
 { rewrite Ej. exact (valOKh_exp k K _ _ V). }
 assert (P160:(2^pK k<=160*Yq k (i0K k+(a-2)) (2+t))%Z).
 { rewrite Ej. pose proof (proj2 (merge_amount k (20+8*(q+2)+6) t K V)) as M.
   unfold lin3e308_gate.amount in M.
   destruct (Z_lt_le_dec (160*Yq k (20+8*(q+2)+6) (2+t)) (2^pK k)) as [Lt|Le];[exfalso;exact (NoPay (M Lt))|exact Le]. }
 assert (N:2*h+4<=cntA (S n) false) by (unfold h;lia).
 pose proof (head_slack n h a t ltac:(clear - A4 a;lia) ltac:(unfold t;(clear - A4 a;lia)) X N Exp P160) as Fits.
 assert (Price:(2^pK k<=1280*Yq k (i0K k+(a-2)) (2+t))%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK k) ltac:(clear;lia) ltac:(unfold pK;(clear - k;lia))). lia. }
 destruct (finish_cross n l h a t g _ mid ltac:(clear - A4 a;lia) ltac:(unfold t;(clear - A4 a;lia)) X N Exp Price Fits Pay Ready)
   as (dst & Go & End).
 exists dst. exact (conj (progress_evstep_trans _ _ _ _ Run Go) End).
Qed.
Theorem site_full_tail n q rear c z post Y T :
 let k:=level n in let l:=Lres (S n) (Fb1R (S n)) in
 partialSpace n q -> mergeFull k (20+8*(q+2)) (3+2*(q+2)) ->
 2*(18+4*q)+12<=cntA (S n) false ->
 pairSite n q rear MergeFour c ->
 den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) z Y ->
 walks (upperP k) (atDate k (S q)) z Y post T ->
 let g:=externalGap k q in
 exists dst,c -[tm]->+ dst /\ (L6K k<=g)%N /\
 tailAt n l (tailPairs q) (tailBase k q) (tailWait q) g (runsZ (upperP k) post T) dst.
Proof.
 intros k l Room Lift Count Site Eq W g.
 destruct (rise_full n q rear c Room Lift Site) as (mid & Run & Up).
 unfold upWithW in Up. fold k in Up. rewrite Eq in Up.
 destruct (full_tail n q Y z mid T post Room Lift Count Up W) as (Pay & _ & dst & Go & End).
 exists dst. exact (conj (progress_trans _ _ _ _ Run Go) (conj Pay End)).
Qed.
End lin3xs8_tail.

Module lin3xs8_stop.
(* The full fourth pair, with and without a saved first marker. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e91_chain lin3e699_guard
 lin3e700_space lin3e712_rest lin3e787_stop lin3e705_end lin3xs8_band lin3xs8_tail lin3e41_tow lin3e570_row lin3e594_prefix lin3e664_solid lin3e672_lean
 lin3e716_rear lin3e716_turn lin3e525_plan lin3e669_origin lin3e695_base lin3e787_pair lin3e37_lean lin3e137_cnt lin3e96_ind lin3f01_trail.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Opaque wideMarker lastTurn lin3e671_law.rootDate lin3f01_trail.tailAt.
Section Full.
Local Notation tailPairs := lin3e705_gate.tailPairs.
Local Notation tailWait := lin3e705_gate.tailWait.
Local Notation tailBase := lin3e705_gate.tailBase.
Local Notation externalGap := lin3e710_exact.externalGap.
Local Notation bOf := lin3xf1_pass.bOf.
Local Notation capOf := lin3xe9_pass.capOf.
Local Notation qeLift := lin3xe9_pass.qeLift.
Local Notation uWide := lin3v16_mfour.uWide.
Theorem full_exact n T (src:Q*tape) : let m:=S n in let k:=level n in let q:=lastTurn k in let g:=externalGap k q in
 k mod 4=2 \/ k mod 4=3 -> 6<=k -> lin3xs8_band.fullFour k q -> 2*(18+4*q)+12<=cntA m false -> 4<=uWide n -> (L6K k<=g)%N ->
 tailAt n (Lres m (Fb1R m)) (tailPairs q) (tailBase k q) (tailWait q) g T src ->
 exists dst c,src -[tm]->+ dst /\ 64<=qeLift n /\ lin3i44_pass.enteredM (capOf n) m (bOf n) (qeLift n) c T dst.
Proof.
 intros m k q g Rt K7 W Count U4 Pay At. assert (K:3<=k) by (clear - K7;lia).
 pose proof (room_to_cross n K7) as Room. fold k q in Room.
 pose proof (lin3xs8_band.chooses_full k q K7 W) as Lift. pose proof (lin3xs8_band.fullcap k q K Lift) as Cap. fold g in Cap.
 unfold bOf,lin3xe9_pass.qeLift,lin3xe9_pass.headOf,lin3xe9_pass.capOf. cbv zeta. fold k q. destruct Rt as [M|M];rewrite M;cbn [Nat.eqb].
 - destruct (lin3i05_law.two_left n M) as (Ev & Two).
   destruct (lin3xs8_enter.full_pinch_pass n q (Fb1R m) g T src Ev Two Room Count Lift U4 Pay Cap At) as (dst & qe & c & Run & Eq & (Q & _) & _ & _ & En).
   exists dst. eexists. split;[exact Run|]. change (turnsLeft (S n) (tailPairs q)) with (uWide n) in Eq,En. fold k in Eq. rewrite <-Eq. split;[exact Q|exact En].
 - destruct (lin3i16_three.three_left n M) as (Ev & One).
   destruct (lin3xs8_series.full_series n q g Room Count Lift Pay) as (Ser & T1 & Sm & U1 & A4 & Xa & N).
   destruct (lin3xs8_wroute.even_entered false n (Fb1R m) _ _ _ g T src Ev One A4 T1 Ser Sm Xa N U4 Pay Cap At) as (dst & qe & c & Run & Sz & Q & _ & En).
   exists dst. eexists. split;[exact Run|].
   assert (Eq:qe=PK k+4+uWide n*(PK k+3)+tailWait q) by (change (uWide n) with (turnsLeft (S n) (tailPairs q));change (qe+3=PK k+7+turnsLeft (S n)
   (tailPairs q)*(PK k+3)+tailWait q) in Sz;clear - Sz;lia).
   change (turnsLeft (S n) (tailPairs q)) with (uWide n) in En.
   rewrite <-Eq. split;[exact Q|exact En].
Qed.

Theorem full_siteR n rear c :
 let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 6<=k -> fullFour k q -> 2*(18+4*q)+12<=cntA (S n) false ->
 siteR n rear c ->
 intact d r (S q) h -> lin3e716_iter.canKeep d r (S q) h ->
 exists dst,c -[tm]->+ dst /\ (L6K k<=externalGap k q)%N /\
 tailAt n (Lres (S n) (Fb1R (S n))) (tailPairs q) (tailBase k q) (tailWait q) (externalGap k q)
   (trailRuns (previousGaps k (S q)) (putRear d r (S q) h rear)) dst.
Proof.
 intros k q d r h K H Count (_ & Sel) In (M & Fit & Force & Digit & Test).
 fold k q in Sel. rewrite (full_stop k q H) in Sel.
 change (pairSite n q rear MergeFour c) in Sel.
 pose proof (room_to_cross n K) as Room. fold k q in Room.
 destruct (bottom_ready k (lin3r_rules.le_4_6 _ K)) as [V Rap]. pose proof (root_lined k (lin3r_rules.le_4_6 _ K)) as L.
 fold d r in V,Rap. fold d in L.
  assert (Old:kept d r (S q) h rear [(passGaps d r (S q) h,None,None)] rear).
 { split;[exact In|]. reflexivity. }
 destruct (turn_kept d r (S q) h rear _ rear V Rap L Test Old M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 change (walks (dP d) (rowIn d r (S q)) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 assert (E0:den (trailRuns (previousGaps k q) rear) 0inf=denZ (upperP k) pre Y).
 { unfold denZ. change (upperP k) with (dP d). rewrite <-Eq. reflexivity. }
 destruct (site_full_tail n q rear c pre post Y T1 Room (chooses_full k q K H) Count Sel E0 Act)
   as (dst & Run & Pay & End).
 exists dst. split;[exact Run|]. split;[exact Pay|].
 assert (Out':runsZ (upperP (level n)) post T1=
   trailRuns (previousGaps (level n) (S (lastTurn (level n)))) (putRear d r (S q) h rear)) by exact Out.
 cbv zeta in End. rewrite Out' in End. exact End.
Qed.

Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation d := (lowD k 3).
Local Notation r := (lin3e504_hist.due k 0).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Rt : k mod 4=2 \/ k mod 4=3.
Hypothesis W : lin3xs8_band.fullFour k q.
Hypothesis Cq : C<q.
(* A full merge always crosses the second visit. If no marker survives,
   the incoming residue is read by that visit itself. *)
Theorem ok_full : StopOK n z (S (S q)).
Proof.
 assert (K:6<=k) by (clear - Kz;lia).
 pose proof (lin3xf1_pass.size_lift n0 z Kz Z1 Rt) as Size.
 exists (capOf n),(lin3xf1_pass.frLift n),(qeLift n),(18+4*q+4). split;[|exact Size].
 right. split;[reflexivity|]. split.
 { exact (lin3xf5_scan.last_bound d r (S q) ltac:(clear - Cq;lia)
     (lin3xs8_fee.fee_cap6 k K P64 ltac:(destruct W as [W1 _];clear - W1;lia))). }
 unfold lin3xs4_stop.twoPass. cbv zeta. intros rear c Site.
 pose proof (lin3w01_gen.trail_count n z Kz) as Count.
 destruct (lin3xe9_pass.last_rows k K Cq) as (In & Keep).
 destruct (full_siteR n rear c K W Count Site In Keep) as (src & Run & Pay & At).
 pose proof (lin3x01_last.wide_turns n z Kz) as [U _].
 assert (U4:4<=uWide n).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(clear;lia) ltac:(clear;lia)) as A.
   change (4^5) with 1024 in A. unfold lin3v16_mfour.uWide in *. clear - U A. lia. }
 destruct (full_exact n _ src Rt K W Count U4 Pay At) as (mid & b & Go & Q64 & En).
 destruct (lin3e715_saved.saved_gaps k (S q) (lin3r_rules.le_4_6 _ K)) as (Len & Tags). cbv zeta in Len.
 destruct Size as (_ & Hh & (W1 & W2) & _).
 pose proof (lin3w16_fold.mark_room n (S z) _ _ _ (eq_trans Kz (Nat.add_succ_r z 6))
   (conj (le_S _ _ (le_n _)) (le_n _)) Hh W1 W2) as Lim.
 assert (P128:128<=upperP (S (S n)+2)).
 { pose proof (proj1 (lin3e707_token.large_scale k ltac:(clear - K;lia))) as B1.
   change (128<=Pnx (PK k)). unfold Pnx,PK. clear - B1. lia. }
 destruct (lin3i47_metfront.met_entered_free _ (S n) (bOf n) (qeLift n) b _ _ mid P128 Tags Q64
   ltac:(rewrite Len;change (upperP (S (S n)+2)) with (upperP k);clear - Lim;lia) En) as (dst & Finish & End).
 rewrite Len in End. exists dst. exact (conj (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run Go) Finish) End).
Qed.
End Full.
End lin3xs8_stop.

Module lin3xt4_gap.
(* CrossOne with a lean head, for every route.
   lean_close : the walk over a trail with a lean head, and the lean unit's dead end in the closing gap, with nothing read behind it. The end depends on
   the side b on which the register arrives: KE -> KV with the head digit x, size w+3; K1 -> KE with digit x, size w+3 (x = 0) or w+2 (x = 1); the
   residue is that of the gap, 3.
   gap_route : the same as a pass of any Route o n (pinch, fold, child, line). *)
Import Individual62 lin3e105_skel lin3e221_loop lin3r_rules lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e36_res lin3e83_law lin3e35_kap lin3e478_moves
 lin3e213_train lin3e93_sweep lin3e709_walk lin3e223_place lin3h96_series lin3e714_reserve lin3v21_tight lin3xt6_core lin3xt6_route.
Local Open Scope nat_scope.
Definition endL (b:bool) := if b then KV else KE.
(* the exit of a route, and the law over any Route o n *)
Definition gapW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t+(if lastSide (rt_f RT) u then 2 else 1)-(lin3h94_tail.tailSeedO o (S n)+1)-rt_x RT.
Definition gapP {o n} (RT:Route o n) u t (e:sst) := lin3e714_reserve.margin (rt_r RT+1) (p4 (upperP (level n))) (endL (lastSide (rt_f RT) u)) (rt_x RT) (gapW RT u t) 3 e.
Theorem gap_route o n (RT:Route o n) Fb h a t g R :
 let m:=S n in let k:=level n in let u:=lin3h94_tail.turnsLeftO o m h in let gl:=lin3v21_three.leanGap k (i0K k+(a-2)) t g in
 4<=a -> firstIndex o h=i0K k+a -> 2*h+4<=cntA m o -> 1<=t -> 2*t+2*u<=cntA m o+2 -> 4<=u ->
 seriesT k gl t (lin3h94_tail.tailSeedO o m+1) u (trlO k (i0K k+(a-2)) t g [] (plan k (lin3h94_tail.tailOffsetO o m) (u-1))) ->
 (14<tokJ k (i0K k+(a-2)+2) (t+2))%Z ->
 (Z.of_N g<=64*p4 (upperP k))%Z -> lin3e105_skel.rN g=3 -> (p4 (P0K k)<=Z.of_N gl)%Z ->
 rt_land RT Fb h a t g R (gapP RT u t) R.
Proof.
 intros m k u gl A4 Xa N T1 Sm U4 Ser T14 Cap Res3 Lr.
 assert (K:3<=k) by (unfold k,level;lia).
 pose proof (count_smallO o n) as Cs. fold m k in Cs.
 destruct (rt_bit RT) as (X1 & Xf). destruct (rt_res RT) as (R0 & R1). pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tag. fold k m in Sz,Tag.
 assert (Gl:(Z.of_N gl<=Z.of_N g)%Z /\ lin3e105_skel.rN gl=3).
 { assert (Pg:(0<Z.of_N gl)%Z).
   { assert (P0:(0<p4 (P0K k))%Z) by apply lin3e213_train.four_pos. lia. }
   unfold gl,lin3v21_three.leanGap in Pg |- *.
   split;[lia|]. rewrite gap_res by lia. exact Res3. }
 destruct Gl as (Gl1 & Gl2).
 apply (rt_open RT);[exact A4|exact Xa|exact N|]. fold k. intros d0 D0.
 destruct (lean_close (rt_r RT) k (rt_x RT) (rt_f RT) (rt_w RT) _ u t gl _ d0 X1 Xf R0 R1 K Ser ltac:(lia) ltac:(lia) ltac:(lia) Sz ltac:(lia) Gl2 D0)
   as (w & obj & len & e & Step & W & _ & _ & M & Eq).
 exists obj,len,e. split;[exact Step|]. split.
 - unfold gapP,gapW. fold k m. replace (rt_w RT+u*(PK k+3)+t+(if lastSide (rt_f RT) u then 2 else 1)-(lin3h94_tail.tailSeedO o m+1)-rt_x RT) with w by lia. exact M.
 - exact (Eq R).
Qed.
End lin3xt4_gap.

Module lin3xt4_ohead.
(* the CrossOne trail head is lean when R > 15/4 (R = X/y, X = 2^pK, y = measured k q; CrossOne is X <= 5 y).
   lin3w26_lean.lean_head is the same for CrossThree. The CrossOne indices are h = 18+4q, t = d = 3+2(q+2), i = j-2.  Level a variable, any route. *)
Import lin3e221_loop lin3e699_pin lin3e699_guard lin3e134_tok lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e35_kap lin3e224_class lin3e787_stop
 lin3f01_enter lin3e137_cnt lin3e700_space lin3e478_seed lin3e705_end lin3f01_tight lin3f01_site.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastTurn trailIndex.
Section One.
Variable n : nat.
Let k := level n.
Let q := lastTurn k.
Let j := firstIndex false (18+4*q).
Let d := (3+2*(q+2))%nat.
Hypothesis K7 : (6<=k)%nat.
Hypothesis Stop : lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne.
Lemma one_low : 2^pK k<=5*lin3e699_pin.measured k q.
Proof.
 pose proof Stop as S0. unfold lin3e787_stop.chooseStop in S0. cbv zeta in S0.
 repeat (match type of S0 with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). lia.
Qed.
Lemma one_prices : let M:=lin3e699_pin.measured k q in
 256*Yq k (j-2) (2+d)=M /\ 256*Yq k (j-2) (2+d)=1021*Yq k (j-2) (1+d) /\
 expOK (j-2) (2+d) /\ (2<=j)%nat /\ (i0K k+(trailIndex k (18+4*q)-2)=j-2)%nat.
Proof.
 intro M.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (K & J & E & I0 & _). fold k in K,J,E,I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 0 I0) as (_ & _ & _ & Ei & _). fold j in Ei,J,I0. fold d in E.
 replace (18+4*q+0)%nat with (18+4*q)%nat in Ei by lia.
 assert (U:Yq k j (2+d)=M) by (rewrite J;exact (lin3e699_guard.meter_formula k (q+2))).
 unfold largeExp in E.
 pose proof (lin3e134_tok.Yq_i2 k K (j-2) (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A.
 replace (j-2+2)%nat with j in A by lia.
 pose proof (lin3e134_tok.Yq_j1 k K (j-2) (1+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B. change (S (1+d)) with (2+d)%nat in B.
 split;[lia|]. split;[lia|]. split;[unfold expOK;lia|]. split;lia.
Qed.
Theorem lean_head_one : 15*lin3e699_pin.measured k q<4*2^pK k -> lin3v21_three.leanHead n (18+4*q) d.
Proof.
 intro Edge. pose proof one_low as Up. destruct one_prices as (Y1 & Y2 & Ex & J2 & Ix). cbv zeta in Y1,Y2.
 pose proof (lin3f01_site.last_room n K7) as N0. fold k in N0. fold q in N0.
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K7)) as (_ & _ & _ & I0 & _). fold k in I0.
 destruct (lin3f01_site.index_facts k (18+4*q) 0 I0) as (_ & A4 & Xa & _).
 replace (18+4*q+0)%nat with (18+4*q)%nat in A4,Xa by lia.
 unfold lin3v21_three.leanHead. cbv zeta. fold k.
 set (m:=S n) in *. set (h:=(18+4*q)%nat) in *. set (u:=turnsLeft m h) in *.
 set (i:=(j-2)%nat) in *.
 assert (Em:(m+3)%nat=k) by (unfold m,k,level;lia).
 destruct (turns_spec m h ltac:(unfold h;lia)) as (U1 & Cn). fold u in U1,Cn.
 assert (Z:cntA m false=(i+2+2*u+leftCount m)%nat) by (unfold i,j,firstIndex,origin in *;lia).
 pose proof (align_last m i u Z) as H. rewrite Em in H.
 destruct (seed_cases m) as (B & D). rewrite Em in D.
 destruct u as [|v];[lia|]. replace (S v-1)%nat with v by lia.
 pose proof (lin3w26_lean.count_above k i d _ _ v B D ltac:(unfold d;lia) Ex H ltac:(lia)) as Low.
 pose proof (count_tight k i d _ _ v B D Ex H ltac:(lia)) as High.
 split;[exact Low|]. unfold firstTag.
 destruct (all_schedules k (tailOffset m) (tailSeed m) v B D) as (_ & (X0 & _) & _).
 apply lin3w26_lean.tag_lean;[|exact X0].
 replace (firstCount k (tailOffset m) (tailSeed m) v+1)%nat with d by lia.
 destruct (lin3w26_lean.price_split k i d (start_at k (tailOffset m)+8*Z.of_nat v) Ex ltac:(lia) X0) as (e & P & Q1 & Q2).
 apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). lia.
Qed.
End One.
End lin3xt4_ohead.

Module lin3xt4_oser.
(* The CrossOne trail when its head is lean: the two premises on firstCount / firstTag (what lin3v21_three.leanHead says) leave only the case seriesT.
   For every level and any origin o. *)
Import lin3e221_loop lin3r_rules lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e221_blocks lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law
 lin3e35_kap lin3f01_tight lin3e227_relay lin3e223_place lin3h05_origin lin3h94_tail lin3h94_fold lin3e223_cycle lin3v21_tight lin3x75_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent upperP.
Theorem series_one_lean o n Q g :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let i:=i0K ka+(a-2) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) ->
 ~enables ka j d ->
 (L6K ka<=g)%N -> (3*p4 (upperP ka)<=Z.of_N g+2)%Z ->
 d<firstCount ka (tailOffsetO o m) (tailSeedO o m) (u-1)+2 -> firstTag ka (tailOffsetO o m) (tailSeedO o m) (u-1)<>None ->
 (seriesT ka (lin3x75_pass.leanGap ka i d g) d (tailSeedO o m+1) u (trlO ka i d g [] (finalPlanO o n k)) /\ (14<tokJ ka (i+2) (d+2))%Z) /\
 1<=u /\ 2*d+2*u<=cntA m o+2 /\ i+2=j.
Proof.
 cbv zeta. intros L Count Gt Bad Pay Pay3 Lc Lt. destruct (lin3x75_pass.price_one o n Q L Count Gt Bad) as (Ex & P).
 destruct Gt as (_ & _ & _ & (En & _)). set (d:=twoExtra _) in *. assert (D1:1<=d) by (unfold d,twoExtra;lia).
 destruct (lin3h96_stop.stop_index o n Q 0 _ d L (eq_sym (Nat.add_0_r _)) ltac:(fold d;lia) ltac:(fold d;lia)) as (K & A4 & X & Ei & Td & _).
 rewrite Nat.add_0_r in Ei.
 destruct (lin3h96_stop.stop_turns o n _ A4 X ltac:(unfold pairsO in *;lia)) as (v & U & B & D & H & Le).
 split;[|split;[lia|split;[unfold firstIndex in Td;destruct o;cbn [origin] in Td;lia|exact Ei]]].
 unfold finalPlanO. rewrite U in Lc,Lt |- *. replace (S v-1) with v in * by lia.
 pose proof (count_tight _ _ d _ _ v B D Ex H P) as Ct.
 destruct (firstTag _ _ _ v) as [p|] eqn:Tg;[|destruct (Lt eq_refl)].
 refine (plan_seriesT _ _ _ v _ d g p K B D _ Tg (or_intror (lin3x75_room.room_token _ _ d _ K D1 Ex P Pay3)) H _ Pay _).
 - lia.
 - unfold expOK in *. lia.
 - replace (i0K _+_) with (indexO o Q+8+6) by (unfold nextEight in Ei;lia).
   exact (proj2 (lin3e221_blocks.enable_down _ _ _ (d+1) K En ltac:(unfold d,twoExtra;lia))).
Qed.
End lin3xt4_oser.

Module lin3xt6_kid.
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e699_guard lin3w48_fast lin3xt6_core lin3xt6_route lin3xt6_three.
Local Open Scope nat_scope.
Local Notation CrossThree := lin3e787_stop.CrossThree.
Local Opaque lastTurn PK.
Theorem three_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossThree -> lin3xp0_read.leanBandX n -> 4<=lin3e705_end.turnsLeft (S n) (20+4*q) ->
 lin3x04_exits.trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q K7 K4 Stop (Gd & Lh & Lr) U4. cbv zeta in Lh,Lr. fold k q in Gd,Lh,Lr. unfold lin3x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 assert (H:18+4*q+2=20+4*q) by (clear;lia).
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 pose proof (three_exit_route n (route_kid n K7 Ev Lc) q rear h a t g R Fb) as X. cbv zeta in X. fold k in X.
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 destruct (X K7 eq_refl Stop Gd Lh Lr (lin3e700_space.room_to_cross n (PeanoNat.Nat.lt_le_incl _ _ K7)) Room2 ltac:(rewrite H;exact U4) TD Pay) as (Eh & Et & L). clear X.
 split;[exact (eq_trans Eh H)|].
 change (kidLand n Fb h a t g R (outP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (18+4*q+2)) (S (3+2*(q+2))) 3) (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps k q) rear)) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs.
 assert (W:outW (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (18+4*q+2)) (S (3+2*(q+2)))=lin3e705_end.turnsLeft (S n) h*(PK k+3)+(3*PK k+8)+S (3+2*(q+2))).
 { rewrite <-Eh. unfold outW,route_kid,kid_at. cbn [rt_w]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k. clear. lia. }
 unfold outP in Qe. rewrite W in Qe.
 exists e. eexists. exists 3,lin3x04_pass.XK,obj,len. split;[exact Step|]. split;[exact Qe|]. split;[left;reflexivity|]. split;[|exact Eq].
 clear - Cs Room2. lia.
Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Wd : lin3xp0_stop.threeWideP k.
Lemma strip_parts : lin3f01_site.threeRoom n q /\ 4<=lin3e705_end.turnsLeft (S n) (20+4*q) /\ lin3x04_exits.trailExit n CrossThree (20+4*q) (3*PK k+8).
Proof.
 assert (K:7<=k) by (clear -Ek;lia). destruct Wd as (Cs & Ed). fold q in Cs,Ed.
 pose proof (lin3xp0_read.lean_strip n (PeanoNat.Nat.lt_le_incl _ _ K) Cs Ed) as Lb.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20. cbv zeta in U20.
 split;[exact (proj1 Lb)|]. split;[exact U20|exact (three_exit_kid n K K4 Cs Lb U20)].
Qed.
End Stop.
End lin3xt6_kid.

Module lin3xu5_head.
(* the trail head of a CrossOne stop is lean when 15*Yq ka j (2+d) < 4 X at the refused crossing (j,d), for either origin o of the pairs (false: pinch, fold, child; true: line).  Arithmetic of the token schedule only: no register, no margin, no reserve cap.
   Yq ka j (2+d) is measured on pinch, fold, child and measuredL on the line, so the premise is R > 15/4 (R = X/y); X <= 5*Yq is the refused crossing itself.
   leanHeadO is lin3v21_three.leanHead for either origin (equal by conversion at o = false). *)
Import lin3e221_loop lin3r_rules lin3e137_cnt lin3e368_origin lin3e36_res lin3e36_resK lin3e92_inv lin3e83_law lin3e35_kap lin3e224_class lin3f01_tight
 lin3e227_relay lin3h05_origin lin3h94_tail lin3e223_cycle lin3e478_seed lin3e134_tok.
Local Open Scope nat_scope.
Definition leanHeadO o n h t : Prop := let m:=S n in let k:=level n in let v:=turnsLeftO o m h-1 in
 t<firstCount k (tailOffsetO o m) (tailSeedO o m) v+2 /\ firstTag k (tailOffsetO o m) (tailSeedO o m) v<>None.
Theorem lean_headO o n Q :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o -> (2^pK ka<=5*Yq ka j (2+d))%Z ->
 (15*Yq ka j (2+d)<4*2^pK ka)%Z -> leanHeadO o n k d.
Proof.
 intros ka m k j d L Count Up Edge.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
 set (a:=trailIndexO ka o k). set (u:=turnsLeftO o m k). set (i:=i0K ka+(a-2)).
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ i+2=j /\ 2*d<=firstIndex o k /\ indexO o Q+8+6=i /\ 3<=d).
 { apply correct_dateO in L.
   unfold i,a,trailIndexO,pairBase,firstIndex,k,pairsO,j,nextEight,indexO,i0K,d,twoExtra,countO.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H K L Og ka; lia). }
 destruct Facts as (A4 & X & Ei & Td & Eb & D3).
 assert (Lg:largeExp ka j d).
 { apply correct_dateO in L. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 assert (Ex:expOK i (2+d)) by (unfold largeExp in Lg;unfold expOK;lia).
 assert (Y1:(Yq ka j (2+d)=256*Yq ka i (2+d))%Z).
 { rewrite <-Ei. apply (lin3e134_tok.Yq_i2 ka K). unfold lin3e134_tok.expZ,expOK in *. lia. }
 assert (Y2:(256*Yq ka i (2+d)=1021*Yq ka i (1+d))%Z).
 { apply (lin3e134_tok.Yq_j1 ka K i (1+d) ltac:(lia)). unfold lin3e134_tok.expZ,expOK in *. lia. }
 assert (N:2*k+4<=cntA m o) by lia.
 assert (M:m+3=ka) by (unfold m,ka,level;lia).
 destruct (turns_specO o m k N) as (U & Lc). fold u in U,Lc.
 assert (Z:cntA m o+origin o=i0K ka+a+2*u+leftCountO o m) by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;lia)) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 unfold leanHeadO. cbv zeta. fold ka m u.
 destruct u as [|v];[(clear - U d ka m;lia)|]. replace (S v-1) with v by lia.
 pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(clear;lia) ltac:(unfold pK;(clear - ka;lia))) as Xp.
 set (T:=(2^pK ka)%Z) in *.
 pose proof (lin3w26_lean.count_above ka i d _ _ v B D ltac:(clear - D3 d;lia) Ex H ltac:(fold T;(clear - A4 Edge T Xp Y1 Y2 a d i j ka;lia))) as Low.
 pose proof (count_tight ka i d _ _ v B D Ex H ltac:(fold T;lia)) as High.
 split;[exact Low|]. unfold firstTag.
 destruct (all_schedules ka (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & (X0 & _) & _).
 apply lin3w26_lean.tag_lean;[|exact X0].
 replace (firstCount ka (tailOffsetO o m) (tailSeedO o m) v+1) with d by lia.
 destruct (lin3w26_lean.price_split ka i d (start_at ka (tailOffsetO o m)+8*Z.of_nat v)%Z Ex ltac:(clear - A4 H a i ka m;lia) X0) as (e & P & Q1 & Q2).
 fold T in Q1. apply (Z.mul_lt_mono_pos_r (2^e) _ _ P). lia.
Qed.
End lin3xu5_head.

Module lin3xu5_route.
(* CrossOne with a lean head for every route (one_route); oneW is the size of the register when it leaves. *)
Import lin3e221_loop lin3r_rules lin3e37_lean lin3e137_cnt lin3e221_blocks lin3e368_origin lin3e36_res lin3e36_resK lin3e35_kap lin3e213_train lin3e216_room
 lin3e709_walk lin3e227_relay lin3e223_place lin3e20_zone lin3h05_origin lin3h94_tail lin3f16_price lin3e704_size lin3e703_open lin3e703_balance lin3e224_rear
 lin3e223_cycle lin3x75_room lin3xt6_route lin3xt4_gap lin3xu5_head.
Local Open Scope nat_scope.
Local Transparent upperP.
Theorem one_route o n (RT:Route o n) Q Fb s0 m0 R :
 let ka:=level n in let m:=S n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let a:=trailIndexO ka o k in let u:=turnsLeftO o m k in
 let g:=(bigToken s0 m0-2)%N in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA m o ->
 gates ka (indexO o Q+8) (S (S (countO o Q))) -> carryData ka (indexO o Q+8) (S (S (countO o Q))) s0 m0 ->
 ~enables ka j d -> leanHeadO o n k d -> 4<=u ->
 rt_land RT Fb k a d g R (gapP RT u d) R.
Proof.
 intros ka m k j d a u g L Count Gt Cd Bad (Lh1 & Lh2) U4.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Pay:(L6K ka<=g)%N).
 { exact (big_gap ka _ (proj1 (base_data _ _ _ _ _ K (ordinary_gates _ _ _ K Gt) Cd))). }
 destruct (carried_token ka _ _ s0 m0 K Gt Cd) as ((Tlo & Thi) & Tm).
 assert (Eg:Z.of_N g=(Z.of_N (bigToken s0 m0)-2)%Z).
 { unfold g. rewrite N2Z.inj_sub;[reflexivity|]. unfold bigToken. lia. }
 rewrite <-Eg in Tlo,Thi,Tm.
 assert (Rg:lin3e105_skel.rN g=3).
 { unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact Tm. }
 destruct (lin3xt4_oser.series_one_lean o n Q g L Count Gt Bad Pay ltac:(fold ka;lia) Lh1 Lh2) as ((Ser & T14) & U1 & Sm & Ei).
 fold ka m k j d a u in Ser,T14,Sm,Ei.
 assert (Facts:4<=a /\ firstIndex o k=i0K ka+a /\ 2*k+4<=cntA m o /\ 1<=d).
 { destruct (next_date o Q) as (Nk & _ & _). rewrite Nk in Count. fold k in Count. unfold fourMore in Count.
   pose proof L as L'. apply correct_dateO in L'. assert (Og:origin o<=1) by (destruct o;cbn [origin];(clear;lia)).
   unfold a,trailIndexO,pairBase,firstIndex,k,pairsO,i0K,d,twoExtra in *.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - Count H K L' Og Tm g ka m;lia. }
 destruct Facts as (A4 & X & N & D1).
 refine (gap_route o n RT Fb k a d g R A4 X N D1 Sm U4 Ser T14 ltac:(fold ka;lia) Rg _).
 fold ka.
 destruct (lin3x75_pass.price_one o n Q L Count Gt Bad) as (Ex & Price). fold ka k a d in Ex,Price.
 pose proof (refused_token ka _ d K D1 Ex Price) as Ct. rewrite cap_small in Ct.
 pose proof (lin3e216_room.compare_p4 (PK ka+4) (upperP ka) ltac:(unfold upperP,Pnx;(clear - A4 a ka;lia))) as W.
 replace (PK ka+4) with (S (S (S (S (PK ka))))) in W by (clear - ka;lia). rewrite !lin3e213_train.fourS in W.
 pose proof (compare_p4 (P0K ka) (upperP ka) ltac:(unfold upperP,Pnx,PK;(clear - A4 a ka;lia))) as W0.
 pose proof (lin3e213_train.four_pos (PK ka)) as F0.
 unfold lin3v21_three.leanGap. rewrite Z2N.id by (clear - A4 Ct F0 Tlo Tm W a d g ka;lia). clear - A4 Ct F0 Tlo Tm W W0 a d g ka;lia.
Qed.
Definition oneW {o n} (RT:Route o n) u t := rt_w RT+u*(PK (level n)+3)+t-(tailSeedO o (S n)+1).
Lemma gapW_side o n (RT:Route o n) u t : rt_x RT=1 -> 1<=t -> gapW RT u t=oneW RT u t+(if lastSide (rt_f RT) u then 1 else 0).
Proof.
 intros X T. unfold gapW,oneW. rewrite X.
 pose proof (rt_size RT) as Sz. pose proof (rt_tag RT) as Tg.
 destruct (lastSide (rt_f RT) u);(clear - Sz T Tg;lia).
Qed.
End lin3xu5_route.

Module lin3xu5_reg.
(* CrossOne with a lean head on the pinch and the fold: the reading of the rear (one_reading_reg) and the sizes on the two routes. *)
Import lin3e221_loop lin3r_rules lin3b2_rle lin3e368_origin lin3e36_res lin3e91_chain lin3e699_guard lin3e20_zone lin3e223_place lin3e705_end lin3f01_site
 lin3e787_stop lin3e700_space lin3e712_rest lin3i03_meter lin3e136_foldv lin3f01_enter lin3xt6_core lin3xt6_route lin3e35_kap lin3e93_sweep lin3xt6_reg
 lin3xt4_gap lin3xu5_route.
Local Open Scope nat_scope.
Local Opaque trailIndex lin3e699_pin.measured previousGaps.
Local Transparent upperP.
Lemma one_facts n rear h a t g R : let k:=level n in let q:=lastTurn k in
 6<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne -> (15*lin3e699_pin.measured k q<4*2^lin3e83_law.pK k)%Z ->
 tailData n q rear lin3e787_stop.CrossOne h a t g R ->
 h=18+4*q /\ a=trailIndex k h /\ t=3+2*(q+2) /\ R=trailRuns (previousGaps k q) rear /\
 (4<=turnsLeft (S n) (18+4*q) -> forall (RT:Route false n) Fb,rt_land RT Fb h a t g R (gapP RT (turnsLeft (S n) (18+4*q)) t) R).
Proof.
 intros k q K7 Stop Edge (Ea & s & mm & CD & TDm). cbv zeta in TDm. destruct TDm as (Hh & Ht & Hg & HR). fold k in Ea,CD.
 split;[exact Hh|]. split;[exact Ea|]. split;[exact Ht|]. split;[exact HR|]. intros U4 RT Fb.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold k q in Room.
 pose proof (lin3f16_gates.previous_gates k q K7 eq_refl (proj1 Room)) as Gt.
 pose proof (lin3e787_stop.stop_exact k q K7 eq_refl) as Bad. rewrite Stop in Bad.
 cbv beta iota zeta delta [lin3e787_stop.stopSpec] in Bad.
 assert (Ej:lin3e227_relay.nextEight (20+8*q+8)=20+8*(q+2)) by (unfold lin3e227_relay.nextEight;lia).
 assert (Ed:lin3e227_relay.twoExtra (S (S (3+2*q)))=3+2*(q+2)) by (unfold lin3e227_relay.twoExtra;lia).
 pose proof (lin3xt4_ohead.lean_head_one n K7 Stop Edge) as Lh.
 pose proof (one_route false n RT q Fb s mm R (proj1 Room)) as T. cbv zeta in T.
 change (lin3h05_origin.indexO false q) with (20+8*q) in T. change (lin3h05_origin.countO false q) with (3+2*q) in T. rewrite Ej,Ed in T.
 change (lin3h05_origin.pairsO false q) with (18+4*q) in T.
 specialize (T ltac:(pose proof (lin3f01_site.last_room n K7) as Lr;fold k q in Lr;unfold lin3h05_origin.pairsO;cbn [lin3e368_origin.origin];lia) Gt CD Bad Lh U4).
 rewrite Ea,Hh,Ht,Hg. exact T.
Qed.
Theorem one_reading_reg n RT M rear (src:Q*tape) : RegRoute n RT M ->
 let m:=S n in let k:=level n in let q:=lastTurn k in let j:=lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3)
   (lin3e504_hist.due k 0) q in let w:=oneW RT (lin3v16_modes.uOne n) (3+2*(q+2)) in
 6<=k -> lin3e787_stop.chooseStop k q=lin3e787_stop.CrossOne -> (15*lin3e699_pin.measured k q<4*2^lin3e83_law.pK k)%Z ->
 4<=lin3v16_modes.uOne n -> 0<j -> w+1+j<=lin3e714_train.limit (upperP k) ->
 tailSite n q rear lin3e787_stop.CrossOne src ->
 exists dst,src -[tm]->+ dst /\ metAt (M (Fb1R m)) m (lin3h97_link.frontS 9 (upperP k) lin3f27_link.FE (w+j)) (den rear) dst.
Proof.
 cbv zeta. intros [Er Ex Ld] K7 Stop Edge U4 J0 Lim (h & a & t & g & R & TD & Pay & At).
 destruct (one_facts n rear h a t g R K7 Stop Edge TD) as (_ & _ & Ht & HR & L).
 specialize (L U4 RT (Fb1R (S n))). apply Ld in L. destruct (L src At) as (mid & Run & Met).
 fold (lin3v16_modes.uOne n) in Met. subst t R.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 pose proof (gapW_side false n RT (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2)) Ex ltac:(lia)) as Gw.
 pose proof (rt_tag RT) as Tg0.
 set (w:=oneW RT (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2))) in *.
 assert (Q64:64<=w) by (unfold w,oneW,PK in *;lia).
 unfold gapP in Met. rewrite Er,Ex,Gw in Met. fold w in Met.
 destruct (lin3e709_walk.lastSide (rt_f RT) (lin3v16_modes.uOne n)).
 - refine (lin3v08_fold.read_gaps n _ None 3 (w+1) _ rear src mid _ _ _ (fun _=>J0) (or_introl eq_refl) _ Run Met);lia.
 - refine (lin3v08_fold.read_gaps n _ (Some false) 3 (w+0) _ rear src mid _ _ _ (fun _=>J0) (or_introl eq_refl) _ Run Met);lia.
Qed.
Lemma oneW_pinch n Ev Two : oneW (route_odd n Ev Two) (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2))=lin3v16_modes.qeOneP n.
Proof.
 unfold oneW,route_odd,lin3v16_modes.qeOneP. cbn [rt_w].
 change (lin3h94_tail.tailSeedO false (S n)) with (lin3e705_end.tailSeed (S n)). unfold lin3e705_end.tailSeed. rewrite Ev,Two. lia.
Qed.
Lemma oneW_fold n Ev One : oneW (route_even false n Ev One) (lin3v16_modes.uOne n) (3+2*(lastTurn (level n)+2))=lin3v16_modes.qeOneF n.
Proof.
 unfold oneW,route_even,lin3v16_modes.qeOneF. cbn [rt_w]. unfold lin3h94_tail.tailSeedO. rewrite Ev,One. lia.
Qed.
End lin3xu5_reg.

Module lin3xu5_stop.
(* The stop CrossOne with a lean head (15/4 < R <= 5, R = X/y) on pinch and fold, for both parities of the turns and every level.
   one_stop_reg : for any RegRoute and any rear, in the form lin3xs4_stop.onePass.
   one_lean_stop : the two routes, front FE, size qeOneP / qeOneF.
   one_whole_stop : with the law for R <= 15/4, the whole range R <= 5 of CrossOne, as a StopOK with one visit of the root (mm = q+1). *)
Import lin3e659_bound lin3e257_measured lin3e221_loop lin3r_rules lin3e699_guard lin3e223_place lin3e83_law lin3e35_kap lin3e787_stop lin3e504_hist
 lin3e91_chain lin3xt6_reg.
Local Open Scope nat_scope.
Local Opaque wideMarker upperP lastTurn.
Definition oneLeanP (k:nat) : Prop := lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossOne /\ (15*lin3e699_pin.measured k (lastTurn k)<4*2^lin3e83_law.pK k)%Z.
(* One law for both routes. *)
Theorem one_stop_reg n z RT M : RegRoute n RT M -> let k:=level n in let q:=lastTurn k in let w:=lin3xu5_route.oneW RT (lin3v16_modes.uOne n) (3+2*(q+2)) in
 k=z+7 -> (64<=lin3e83_law.pK k)%Z -> oneLeanP k -> lin3ex4_pass.sizeP n z (M (Fb1R (S n))) lin3f27_link.FE w (18+4*q+0) ->
 lin3xs4_stop.onePass n (M (Fb1R (S n))) lin3f27_link.FE w.
Proof.
 intros RG k q w Kz P64 (St & Ed) Sz. fold q in St,Ed. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3w23_pinch1.one_turns n z Kz) as U1.
 pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) P64) as Lm. fold q in Lm.
 assert (Rm:w+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (lin3w16_fold.mark_room n (S z) _ _ _ (eq_trans Kz (Nat.add_succ_r z 6)) (conj (le_n _) (le_S _ _ (le_n _))) Hh W1 W2). }
 unfold lin3xs4_stop.onePass. cbv zeta. intros rear c Site. fold k q.
 destruct (lin3xs4_more.one_siteO n rear c (PeanoNat.Nat.lt_le_incl _ _ K) St Site) as (c1 & R0 & Ts).
 destruct (lin3xu5_reg.one_reading_reg n RT M rear c1 RG (PeanoNat.Nat.lt_le_incl _ _ K) St Ed U1 Lm ltac:(clear - Rm;fold k q w;lia) Ts) as (mid & Run & At).
 exists mid. split;[exact (evstep_progress_trans _ _ _ _ R0 Run)|exact At].
Qed.
Theorem one_lean_pinch n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 -> oneLeanP k ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M2 St. assert (N4:2<=n) by (clear - Kz Z1;unfold k,level in Kz;lia). set (q:=lastTurn k) in *.

 pose proof (lin3ex4_pass.cap_pinch n0 (S z) M2 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3i08_pass.startMeter (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v16_modes.qeOneP n) (18+4*q+0)).
 { apply (lin3ex4_pass.size_of n (S z) _ _ _ 0);[clear;lia|discriminate| | |exact Cap];
   unfold lin3v16_modes.qeOneP,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;clear;lia. }
 destruct (lin3i05_law.two_left n M2) as (Ev & Two).
 do 4 eexists. split;[|exact Sz].
 rewrite <-(lin3xu5_reg.oneW_pinch n Ev Two) in Sz|-*.
 exact (one_stop_reg n z _ _ (reg_pinch n Ev Two) Kz P64 St Sz).
Qed.
Theorem one_lean_fold n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=3 -> oneLeanP k ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M3 St. assert (N4:2<=n) by (clear - Kz Z1;unfold k,level in Kz;lia). set (q:=lastTurn k) in *.
 pose proof (lin3ex4_pass.cap_fold n0 (S z) M3 N4) as Cap. fold n in Cap.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.FE (lin3v16_modes.qeOneF n) (18+4*q+0)).
 { apply (lin3ex4_pass.size_of n (S z) _ _ _ 0);[clear;lia|discriminate| | |exact Cap];
   unfold lin3v16_modes.qeOneF,lin3v16_modes.uOne;rewrite ?Nat.add_0_r;fold k q;clear;lia. }
 destruct (lin3i16_three.three_left n M3) as (Ev & One).
 do 4 eexists. split;[|exact Sz].
 rewrite <-(lin3xu5_reg.oneW_fold n Ev One) in Sz|-*.
 exact (one_stop_reg n z _ _ (reg_fold n Ev One) Kz P64 St Sz).
Qed.
Theorem one_lean_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 -> oneLeanP k ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof. intros n k Kz Z1 P64 [M|M] St;[exact (one_lean_pinch n0 z Kz Z1 P64 M St)|exact (one_lean_fold n0 z Kz Z1 P64 M St)]. Qed.
Theorem one_whole_pass n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossOne ->
 exists M fr qe h,lin3xs4_stop.onePass n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 P64 M4 St.
 destruct (Z_lt_le_dec (15*lin3e699_pin.measured k (lastTurn k)) (4*2^lin3e83_law.pK k)) as [Ed|Ed].
 - exact (one_lean_stop n0 z Kz Z1 P64 M4 (conj St Ed)).
 - apply (lin3xs4_stop.stop_one n0 (S z) (eq_trans Kz (Nat.add_succ_r z 6)) P64).
   + exact M4.
   + left. split;[exact St|right;exact Ed].
Qed.
Theorem one_whole_stop n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 0<=z -> (64<=lin3e83_law.pK k)%Z -> k mod 4=2 \/ k mod 4=3 ->
 lin3e787_stop.chooseStop k (lastTurn k)=lin3e787_stop.CrossOne -> lin3xs4_stop.StopOK n z (S (lastTurn k)).
Proof.
 intros n k Kz Z1 P64 M4 St. destruct (one_whole_pass n0 z Kz Z1 P64 M4 St) as (M & fr & qe & h & Pa & Sz).
 exists M,fr,qe,h. split;[left;exact (conj eq_refl Pa)|exact Sz].
Qed.
End lin3xu5_stop.

Module lin3xu5_kid.
(* The whole range R <= 5 of the stop CrossOne on the child: no premise on the head. *)
(* The child's exit for R <= 15/4 as an instance. *)
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e699_guard lin3w48_fast lin3xt6_core lin3xt6_route.
Local Open Scope nat_scope.
Local Notation pK := lin3e83_law.pK.
Local Notation CrossOne := lin3e787_stop.CrossOne.
Local Opaque lastTurn PK.
Theorem one_exit_kid n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3xu5_stop.oneLeanP k -> 4<=lin3e705_end.turnsLeft (S n) (18+4*q) ->
 lin3x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 (Stop & Edge) U4. fold q in Stop,Edge. unfold lin3x04_exits.trailExit. cbv zeta. fold k q. intros rear h a t g R Fb TD Pay.
 destruct (lin3f02_site.four_single n K4) as (Ev & Lc).
 destruct (lin3xu5_reg.one_facts n rear h a t g R (PeanoNat.Nat.lt_le_incl _ _ K7) Stop Edge TD) as (Eh & _ & Et & HR & L). fold k q in Eh,Et,HR,L.
 specialize (L U4 (route_kid n K7 Ev Lc) Fb).
 change (kidLand n Fb h a t g R (lin3xt4_gap.gapP (route_kid n K7 Ev Lc) (lin3e705_end.turnsLeft (S n) (18+4*q)) t) R) in L.
 unfold kidLand in L. cbv zeta in L. fold k in L.
 destruct L as (e & obj & len & Step & Qe & Eq).
 split;[exact Eh|]. rewrite <-Eh in Qe,U4.
 pose proof (lin3h96_series.count_smallO false n) as Cs. fold k in Cs.
 pose proof (lin3f01_site.last_room n (PeanoNat.Nat.lt_le_incl _ _ K7)) as Room2. fold k q in Room2.
 set (u:=lin3e705_end.turnsLeft (S n) h) in *.
 assert (W:lin3xt4_gap.gapW (route_kid n K7 Ev Lc) u t=u*(PK k+3)+(PK k+4)+t-(if lin3e709_walk.lastSide false u then 0 else 1)).
 { unfold lin3xt4_gap.gapW,route_kid,kid_at. cbn [rt_w rt_x rt_f]. unfold lin3h94_tail.tailSeedO.
   change (lin3h94_tail.leftCountO false (S n)) with (lin3e705_end.leftCount (S n)). rewrite Ev,Lc. fold k.
   destruct (lin3e709_walk.lastSide false u);clear;lia. }
 unfold lin3xt4_gap.gapP in Qe. rewrite W in Qe. cbn [rt_r rt_x rt_f route_kid kid_at] in Qe. fold k in Qe.
 exists e,(u*(PK k+3)+(PK k+4)+t-(if lin3e709_walk.lastSide false u then 0 else 1)),3,(if lin3e709_walk.lastSide false u then lin3x04_pass.XV else lin3x04_pass.XE),obj,len.
 split;[exact Step|]. split;[destruct (lin3e709_walk.lastSide false u);exact Qe|]. split;[left;reflexivity|].
 split;[|rewrite Eq,HR;reflexivity].
 rewrite Et. clear - Cs Room2 K7. destruct (lin3e709_walk.lastSide false u);lia.
Qed.
Theorem one_exit_whole n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=CrossOne -> 4<=lin3e705_end.turnsLeft (S n) (18+4*q) ->
 lin3x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 intros k q K7 K4 Stop U4.
 destruct (Z_lt_le_dec (15*lin3e699_pin.measured k q) (4*2^pK k)) as [Ed|Ed].
 - exact (one_exit_kid n K7 K4 (conj Stop Ed) U4).
 - exact (lin3x04_exits.one_exit n K7 K4 Stop (or_intror Ed) U4).
Qed.
Section Stop.
Variables (n z:nat).
Let k := level n.
Let q := lastTurn k.
Hypothesis Ek : k=z+7.
Hypothesis K4 : k mod 4=0.
Hypothesis Cs : lin3e787_stop.chooseStop k q=CrossOne.
Lemma one_parts : 7<=k /\ PK k+4<=4*PK k+9 /\ 4<=lin3e705_end.turnsLeft (S n) (18+4*q) /\ lin3x04_exits.trailExit n CrossOne (18+4*q) (PK k+4).
Proof.
 assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3x04_stop.turns_any n z (18+4*q) Ek ltac:(clear;fold k q;lia)) as U18. cbv zeta in U18.
 split;[exact K|]. split;[generalize (PK k);clear;intros;lia|]. split;[exact U18|exact (one_exit_whole n K K4 Cs U18)].
Qed.
End Stop.
End lin3xu5_kid.

Module lin3xu5_line.
(* CrossOne with a lean head on the line: the pass of the last turn (pass_one_lean). The front afterwards depends on the parity of the turns (frontLean). *)
Import Znumtheory Zpow_facts lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section One.
Variables (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation uu := (lin3h94_tail.turnsLeftO true (S n) kk).
Definition frontLean : lin3f27_link.front := if Nat.even uu then lin3f27_link.FV else lin3f27_link.FE.
Theorem pass_one_lean : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL ->
 ~lin3e221_blocks.enables ka jj dd -> lin3xu5_head.leanHeadO true n kk dd ->
 lin3x07_site.passF n (wid n) frontLean (lin3x32_one.qeOne n).
Proof.
 intros Irr K FD Bad Lh FbN Rr c Bs.
 destruct (lin3v20_room.stop_room n Irr ltac:(lia)) as (Ev & Lc & Count & _ & Fit & _ & U4 & _).
 destruct (lin3x75_tail.tail_oneO_any true n FbN QL Rr c FD Count Fit Bad Bs) as (s & x & mid & Run1 & Gt & Cd & Tl).
 pose proof (lin3xu5_route.one_route true n (lin3xt6_route.route_even true n Ev Lc) QL FbN s x Rr FD Count Gt Cd Bad Lh U4 mid Tl) as (dst & Run2 & Md).
 exists dst,3. split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[left;reflexivity|].
 unfold lin3xt4_gap.gapP in Md.
 rewrite (lin3xu5_route.gapW_side true n (lin3xt6_route.route_even true n Ev Lc) uu dd eq_refl ltac:(unfold lin3e227_relay.twoExtra;clear;lia)) in Md.
 assert (W:lin3xu5_route.oneW (lin3xt6_route.route_even true n Ev Lc) uu dd=lin3x32_one.qeOne n).
 { unfold lin3xu5_route.oneW,lin3xt6_route.route_even,lin3x32_one.qeOne. cbn [lin3xt6_route.rt_w]. unfold lin3h94_tail.tailSeedO. rewrite Ev,Lc. clear. lia. }
 rewrite W in Md. unfold frontLean.
 change (lin3e709_walk.lastSide (lin3xt6_route.rt_f (lin3xt6_route.route_even true n Ev Lc)) uu) with (xorb false (Nat.even uu)) in Md.
 destruct (Nat.even uu);exact Md.
Qed.
End One.
End lin3xu5_line.

Module lin3xu5_lnum.
(* The line's stop CrossOne by its number test, X <= 5 y (R <= 5; X = 2^pK, y = measuredL), with no condition on the head and none on k mod 8.
   lean_head_line: the head is lean when 15 y < 4 X. line_one_whole: the pass of the last turn, with exit size qeShort. *)
Import Znumtheory Zpow_facts lin3r_rules lin3e35_kap lin3e36_res lin3e83_law lin3e227_relay lin3e221_loop lin3e368_origin lin3h05_origin lin3h92_meter.
Local Open Scope nat_scope. Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Opaque pK Yq lin3h92_meter.lastTurnL.
Theorem lean_head_line n : let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (level n mod 4=1)%nat -> (9<=k)%nat -> (first_dateO true k<=Q)%nat -> 2^pK k<=5*y -> 15*y<4*2^pK k -> lin3xu5_head.leanHeadO true n (pairsO true Q) (twoExtra (S (S (countO true Q)))).
Proof.
 intros k Q y Irr K FD Up Ed.
 destruct (lin3v20_room.stop_room n Irr (PeanoNat.Nat.le_trans 5 9 _ ltac:(lia) K)) as (_ & _ & Count & _).
 assert (U:Yq k (nextEight (indexO true Q+8)) (2+twoExtra (S (S (countO true Q))))=y).
 { replace (nextEight (indexO true Q+8)) with (17+8*(Q+2))%nat by (unfold nextEight,indexO;cbn [origin];clear;lia).
   replace (twoExtra (S (S (countO true Q)))) with (2+2*(Q+2))%nat by (unfold twoExtra,countO;cbn [origin];clear;lia).
   exact (meter_formulaL k (Q+2)). }
 apply (lin3xu5_head.lean_headO true n Q FD Count);fold k;rewrite U;assumption.
Qed.

Section WidthS.
Theorem line_one_whole n : let k:=level n in let Q:=lastTurnL k in let y:=measuredL k Q in
 (level n mod 4=1)%nat -> (9<=k)%nat -> (first_dateO true k<=Q)%nat -> 0<y -> 2^pK k<=5*y ->
 exists fr,lin3x07_site.passF n (fun FbN=>lin3e395_band.initial_width (S n) FbN) fr (lin3x07_short.qeShort n).
Proof.
 intros k Q y Irr K FD P Up. assert (K7:(7<=k)%nat) by (clear - K;lia).
 rewrite <-(lin3x32_one.size_one n K Irr).
 destruct (Z_lt_le_dec (15*y) (4*2^pK k)) as [Ed|Ed].
 - eexists. exact (lin3xu5_line.pass_one_lean n Irr K FD (lin3x75_band.line_one_refused n K7 FD Up) (lean_head_line n Irr K FD Up Ed)).
 - eexists. exact (lin3x32_one.pass_oneF n Irr K FD (lin3x32_band.line_one_band n K7 FD P Ed)).
Qed.
End WidthS.
End lin3xu5_lnum.

Module lin3xz3_deep.
(* The numbers and the reading of the strip tape S i at either head digit x0,
   for every i with S i + f <= P, f any floor index (lin3xx3_fit.floorOK). *)
Import Individual62 lin3r_rules lin3e20_zone lin3e35_kap lin3b1_jump lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque lin3e93_sweep.p4 shortCost shortToken.
Section Deep.
Variables (P f h i:nat) (x:Z).
Hypothesis Rg : RegSz P.
Hypothesis Ch : ChSz P.
Hypothesis M4 : (P mod 4=0)%nat.
Hypothesis X3 : x mod 4=3.
Hypothesis H2 : (2<=h)%nat.
Hypothesis J : (h+S i<P)%nat.
Hypothesis J2 : (S i+f<=P)%nat.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis W : windowed P h x.
Hypothesis Sl : exists a b G,highSlot P x a b G.
Hypothesis On : onStrip P (S i) x.
Theorem deep_facts :
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 length ws=i /\ (1<=n<=P)%nat /\ q=(P-S i+(P-n))%nat /\ Forall (lin3xx3_fit.fitF P f) (List.map (fun m=>Z.to_N (m-2)) (List.app (sixLabel P::ws) [v])) /\
 lin3xx3_fit.fitF P f (Z.to_N (shortToken q n T-2)) /\ rN (Z.to_N (shortToken q n T-2))=0%nat /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0 /\
 (n,T)=fst (lin3e775_law.priceSeek P (lowered P (S i) x)) /\ lin3xu3_num.stopAt P n T.
Proof.
 pose proof (lin3xw4_num.high_fallen P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as F. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct (lin3xw3_fall.fall_facts _ _ _ _ _ _ _ _ _ F) as (Len & R). split;[exact (Nat.succ_inj _ _ Len)|exact R].
Qed.
Theorem room_two g : 446*(scale P*scale P)<=Z.of_N g -> Z.of_N g<=64*p4 (Pnx P) -> rN g=3%nat -> lin3xw4_num.roomFor P i x g 3.
Proof.
 intros Fl Fu Fr. unfold lin3xw4_num.roomFor. pose proof (lin3xw4_num.high_fallen P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as F. destruct (cascadeH P i x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_two _ _ _ _ _ _ _ _ _ F g Fl Fu Fr).
Qed.
Theorem room_zero b c : lin3e42_fast.RegA P -> lin3e722_price.earlyPrice P b -> lin3e722_price.earlyPrice P c -> lin3xw4_num.roomFor P i x (lin3e271_full.train_cost P b c) 1.
Proof.
 intros RA Eb Ec. unfold lin3xw4_num.roomFor. pose proof (lin3xw4_num.high_fallen P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as F. destruct (lin3xw4_num.strip_price P i x ltac:(lia) On) as (_ & Xl). pose proof (scale_pos P) as X0.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_zero _ _ _ _ _ _ _ _ _ F b c RA Eb Ec ltac:(lia)).
Qed.
Local Open Scope nat_scope.
Theorem deep_slot x0 mg g b : x0<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xw4_read.deepRead P i x g b -> lin3xv7_root.readP x0 mg P (fun R=>highBack P i x g (runsB P b R)) (lin3xv7_root.endF b) (lin3xv7_root.endG x0 P b).
Proof.
 intros X01 R0 R1 Rd. pose proof (lin3xw4_num.high_fallen P f h i x Rg Ch M4 X3 H2 J J2 Fo W Sl On) as F. unfold highBack. unfold lin3xw4_read.deepRead,lin3xw4_num.roomFor in Rd.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. exact (lin3xw3_fall.fall_slot _ _ _ _ _ _ _ _ _ F x0 mg g b X01 R0 R1 Rd).
Qed.
End Deep.
End lin3xz3_deep.

Module lin3ya0_free.
(* The entry of a level as the level theorems use it: entryF n0 z src says that src is the start of level n0+5 = z+7 with a sound left word. *)
Import lin3r_rules.
Local Open Scope nat_scope.
Definition entryF := lin3v05_end.entW.
End lin3ya0_free.

Module lin3ya1_cond.
(* Child and line steps between regular entries. *)
Import lin3r_rules lin3ex1_levels lin3ya0_free.
Local Open Scope nat_scope.
Definition kidStep (n0 z:nat) : Prop := forall src:Q*tape,c0 -[tm]->+ src -> entryF n0 z src -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Theorem kid_stepAt k : 8<=k -> k mod 4=0 -> kidStep (k-5) (k-7) -> stepAt k.
Proof. intros K M H. destruct (shift8 k K) as (j & E). subst k. unfold stepAt. rewrite M. intros c (Start & En). exact (H c Start En). Qed.
End lin3ya1_cond.
