From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e0_to_e0_fastphi e107_to_e472_return e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int
 e122_to_i44_rear e131_to_f79_base e20_to_xh4_ser e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up e311_to_e525_entry
 e318_to_i23_rows e331_to_e709_stage e33_to_e108_tow e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow e445_to_i49_final
 e450_to_xw2_fold e478_to_e478_gen e478_to_f03_fits e495_to_e498_short e516_to_e581_gate e540_to_e559_prefix e556_to_i44_tape e573_to_e601_four
 e623_to_w03_size e726_to_xu2_inst e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e9_to_e16_pi f57_to_xw7_clock zl4_clock_to_clock.
(* Level 4, the root row at dates 48 and 49: the root date is 49, the row pays there, and its first number over the ceiling is number 12, counted from 0; then one unpaid visit of any row. *)
From Coq Require Arith List ZArith NArith Lia.
From BusyCoq Require BB62 Helper TM Individual62 ES_v3.
From L3 Require lin3e707_cost lin3zh4_num lin3e27_geo lin3i20_start lin3zl4_child lin3r_rules lin3e221_loop lin3e35_kap lin3i04_start lin3e93_sweep
 lin3f80_f26_generic.
Unset Lia Cache.
Unset Nia Cache.
(* The root date of level 4 is 49 and the root pays there; the same final visit applies to any saved row. *)
Section J4_r3.
Import lin3zl4_child Arith List ZArith NArith Lia lin3e659_bound lin3e663_drift lin3e27_geo lin3e38_sz lin3e38_k2 lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e504_hist lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3e671_law ListNotations lin3i20_start lin3e547_product lin3e309_factors lin3w13_rootg lin3e695_law.
Local Open Scope Z_scope.
Local Transparent base_power pK root_power.
Lemma p4k : 64<=pK 4. Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.
Local Opaque startMass limitMass root_power base_power kap2K pK AP lin3i04_start.N1 lin3i04_start.N2 cL20 lin3e38_fin.M2K lin3h15_e504_hist.due upperP vL capital lowD tollL Yq.
Theorem date4 : rootDate 4=49%nat.
Proof.
 refine (lin3zh4_num.date_ok 4 49 (le_n _) p4k ltac:(lia) _ _);vm_cast_no_check (eq_refl true).
Qed.
Theorem over4 : lin3e548_cut.firstOver 4 49.
Proof. rewrite <-date4. apply root_date. lia. Qed.
Theorem first4 : rootFirst 4 49.
Proof.
 left. apply (lin3w24_rootg.over_toll4 4 49 24 (le_n _) p4k ltac:(lia)).
 apply Z.leb_le. vm_cast_no_check (eq_refl true).
Qed.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
Theorem keep49 : lin3e716_iter.canKeep (lowD 4 3) (lin3e504_hist.due 4 0) 49 25.
Proof.
 destruct (bottom_ready 4 (le_n _)) as [V A].
 destruct (lin3e716_seed.first_initial 4 49 (le_n _) first4) as [J H].
 pose proof (proj1 (proj2 (lin3e669_align.first_prefix 4 49 (le_n _) over4))) as M.
 exact (lin3e716_iter.keep_later _ _ 49 _ 0 V eq_refl A (lin3e669_align.bottom_long 4 49 49 (le_n _) over4 (le_n _)) M J H (lin3e695_low.root_marks 4 49 (le_n _) over4) 0).
Qed.
End J4_r3.
(* From the state at date 48 to the child. B, the runs behind the root row, is a variable. *)
Section J4_r4.
Import lin3zl4_child lin3zl4_clock List Arith Lia ZArith NArith Individual62 ES_v3 lin3r_rules lin3e34_tr lin3b2_rle lin3e221_loop lin3e223_place lin3e20_zone lin3e257_measured lin3e259_index ListNotations.
Local Open Scope nat_scope.
Local Opaque upperP.
Notation lineD k := (lowD k 3).
Notation due0 k := (lin3e504_hist.due k 0).
(* date 48 -> date 49: the root row moves by one idle step, all behind it stays *)
Theorem land49 B c : joinAt 0 48 B c -> exists dst,c -[tm]->+ dst /\ lin3e786_clock.arrived 0 49 B dst.
Proof.
 intros (R & z & Sh & St & Vis & At & Eq).
 assert (K:4<=4) by exact (le_n _).
 destruct (lin3e578_idle.idle_head 4 48 z K Sh (proj1 over4 48 ltac:(lia)) ltac:(discriminate) St) as (w & Up & Sw & Tl).
 destruct (step48 _ R z w c Up At) as (dst & Run & Next).
 exists dst. split;[exact Run|]. exists R,(List.tl z). split;[|exact Eq].
 exists w. split;[exact (lin3e544_move.root_rise 4 48 _ z w K eq_refl Up Sh)|]. split;[exact Sw|]. split;[|exact (conj Next Tl)].
 pose proof (lin3e551_path.sight_step 4 48 z w K (lin3e551_stamp.sent_rise 4 48 _ z w K eq_refl Up Sh)) as S.
 unfold lin3e551_path.sight in S. rewrite Vis in S. exact (f_equal (@snd _ _) S).
Qed.
Definition rear49 G a b B := lin3e716_rear.putRear (lineD 4) (due0 4) 49 25 (trailRuns [G] (runsA (upperP 4) a (runsB (upperP 4) b B))).
Theorem clock_child B c : joinAt 0 48 B c -> exists G a b g R dst,
 lin3e720_land.slots 4 49=(25,G,a,b) /\ c -[tm]->+ dst /\
 lin3f01_site.tailData 0 49 (rear49 G a b B) lin3e787_stop.CrossThree 216 428 106 g R /\ (lin3e37_lean.L6K 4<=g)%N /\
 lin3f02_child.atChild 1 (lin3e91_chain.Fb1R 1) (lin3e705_end.tailSeed 1+1) (lin3e108_l1s.trlG 4 g (lin3e706_single.finalPlan 0 216)) (lin3e706_single.rearRuns 0 216 428 106 g R) dst.
Proof.
 intro J. destruct (land49 B c J) as (c1 & R1 & A).
 destruct (lin3e786_fields.landed_fields 0 49 c1 B (le_n _) over4 A) as (G & a & b & S & _ & _ & I & On).
 pose proof (lin3e716_fields.root_kept (lineD 4) (due0 4) 49 25 G a b B I) as Kp.
 destruct (lin3e787_shift.visit_now 0 49 25 _ _ _ c1 (proj1 room4) keep49 On Kp) as (c2 & R2 & Sh).
 destruct (shift_child _ c2 Sh) as (g & T & dst & Run & D).
 exists G,a,b,g,T,dst. split;[exact S|].
 split;[exact (progress_trans _ _ _ _ R1 (progress_trans _ _ _ _ R2 Run))|exact D].
Qed.
End J4_r4.
(* Compare exact gains for the two entries straddling the ceiling.
   At entry 12 the mass is at most 41 times the limiting mass,
   leaving at least a quarter of the root power to spare at the toll. *)
Section J4_r6.
Import Arith List ZArith NArith Lia lin3e41_tow lin3e35_kap lin3e659_bound lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors lin3e504_hist lin3e547_product lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3i04_start lin3i20_start lin3w13_rootg.
Local Open Scope Z_scope.
Local Opaque startMass limitMass root_power base_power kap2K pK AP N1 N2 cL20 M2K lin3h15_e504_hist.due upperP vL capital lowD tollL Yq gainAt valueAt wideMarker.
Local Notation v k u j := (valueAt (lowD k 3) (due k 0%nat) u j).
Lemma room_toll k u j : (4<=k)%nat -> 64<=pK k -> (j<=u)%nat ->
 (1*gainAt lam2 u j+41)*Yq k 20 5*N1<=41*(N2*base_power k) ->
 4^Z.of_nat (upperP k)<=4*(tollL (upperP k)-v k u j).
Proof.
 intros K P J T.
 pose proof (lin3w22_mid.part_mass k _ 1 41 K P (lin3w22_mid.gain_nn u j) ltac:(lia) ltac:(lia) T) as M.
 rewrite Z.mul_1_l in M.
 pose proof (mass_mark _ (due k 0%nat) u j (proj1 (proj1 (bottom_ready k K))) J) as E.
 rewrite cap_row,mass_row,lam_row in E. rewrite <-E in M.
 pose proof (lin3zh4_num.limit_high k K) as U. rewrite rp_form in U. unfold lam2 in U.
 pose proof (kap_nn k K). pose proof (lin3h78_wide.toll_form _ (reg_row k K)).
 pose proof (lin3w22_mid.upper_big k K) as B. change (2^20) with 1048576 in B. lia.
Qed.
Theorem value12 : (AP (upperP 4)<v 4 49 12 /\ 4^Z.of_nat (upperP 4)<=4*(tollL (upperP 4)-v 4 49 12))%Z.
Proof.
 split.
 - apply (lin3w24_rootg.over_mass 4 49 12 _ 1 8 (le_n _) p4k ltac:(lia) eq_refl ltac:(rewrite Z.mul_1_l;exact (lin3w24_rootg.ap_mass 4 (le_n _)))).
   apply Z.leb_le. vm_cast_no_check (eq_refl true).
 - apply (room_toll 4 49 12 (le_n _) p4k ltac:(lia)). apply Z.leb_le. vm_cast_no_check (eq_refl true).
Qed.
Lemma low_entries u i j : (i<=j<=u)%nat ->
 (gainAt lam2 u j+29)*Yq 4 20 5*N1<=30*(N2*base_power 4) ->
 v 4 u i<=AP (upperP 4).
Proof.
 intros [I J] T. destruct (proj1 (bottom_ready 4 (le_n _))) as (D & _ & B & _).
 exact (Z.le_trans _ _ _ (mark_order _ _ u i u j D B ltac:(lia) J (le_n _) I)
   (under_ap 4 u j (le_n _) p4k J T)).
Qed.
Theorem between12 : (AP (upperP 4)<v 4 49 12<tollL (upperP 4))%Z.
Proof.
 destruct value12 as [A B]. split;[exact A|].
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP 4)) eq_refl (Zle_0_nat (upperP 4))) as H.
 revert B H. generalize (4^Z.of_nat (upperP 4)) (tollL (upperP 4)) (v 4 49 12). clear. intros. lia.
Qed.
Local Open Scope nat_scope.
Theorem marker49 : wideMarker (lowD 4 3) (due 4 0) 49=12.
Proof.
 destruct (lin3e663_drift.reached_bar (lowD 4 3) (due 4 0) 49 12 ltac:(apply Nat.leb_le;reflexivity) (proj1 value12)) as [H L].
 destruct (Nat.eq_dec (wideMarker (lowD 4 3) (due 4 0) 49) 12) as [E|E];[exact E|].
 exfalso. refine (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ H _)).
 refine (low_entries 49 (wideMarker (lowD 4 3) (due 4 0) 49) 11 ltac:(clear - L E;lia) _).
 apply Z.leb_le. vm_cast_no_check (eq_refl true).
Qed.
Lemma plain_root : lin3e725_tag.plainRow (lowD 4 3) (due 4 0).
Proof. exact (lin3i49_form.plain_root 4 (le_n _)). Qed.
Theorem marks49 : lin3e725_tag.pricesFit (lowD 4 3) (due 4 0) 49 25.
Proof.
 apply (lin3e725_tag.tags_before _ _ 48 25 plain_root ltac:(lia)). intros j J.
 refine (low_entries 48 j 24 ltac:(lia) _). apply Z.leb_le. vm_cast_no_check (eq_refl true).
Qed.
Theorem marks50 : lin3e725_tag.pricesFit (lowD 4 3) (due 4 0) 50 12.
Proof. pose proof (lin3e725_tag.emitted_tags _ _ 49 plain_root) as H. rewrite marker49 in H. exact H. Qed.
(* far from the toll, for every length of sweep that is allowed *)
Theorem clear49 y : y<=lin3e714_train.limit (upperP 4) -> (64*lin3e111_marg.BQ y<=tollL (upperP 4)-valueAt (lowD 4 3) (due 4 0) 49 12)%Z.
Proof.
 intro Y. pose proof (proj1 (reg_row 4 (le_n _))) as R.
 pose proof (lin3e707_cost.fine_cost (upperP 4) y ltac:(lia) Y) as C.
 rewrite lin3e93_sweep.p4_eq in C.
 (* Compare the two fractions before substituting the large power. *)
 assert (pay : forall cost gap power:Z,
   (0<=power -> 1048576*cost<=power -> power<=4*gap -> 64*cost<=gap)%Z).
 { clear. intros. lia. }
 exact (pay _ _ _ (Z.pow_nonneg 4 (Z.of_nat (upperP 4)) ltac:(clear; lia)) C (proj2 value12)).
Qed.
End J4_r6.
(* lean_visit: one unpaid visit of any row at any date u>=3. The distance to the toll is asked for at this date only. Then the size of the root row at level 4. *)
Section J4_r7.
Import lin3zl4_child Arith List ZArith NArith Lia Individual62 ES_v3 lin3b2_rle lin3e0_fastphi lin3e9_unit lin3e20_zone lin3e41_tow lin3e108_l1 lin3e111_marg lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop lin3e714_train lin3e715_saved lin3e716_rear lin3e717_paid ListNotations lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e725_tag lin3f17_item lin3f17_row lin3e93_sweep lin3e223_place lin3e257_measured lin3e504_hist lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Theorem lean_visit d r mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 (1<=mg)%Z -> 128<=P -> 3<=u -> plainRow d r -> lin3e318_three.rapid d -> linedUp d -> canKeep d r u m -> pricesFit d r u m ->
 (AP P<x<tollL P)%Z -> (forall y,(y<=limit P)%nat -> (64*BQ y<=tollL P-x)%Z) ->
 h+2<=m -> 64<=q -> q+P+4+(m-h)<=limit P -> rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ rowAt mg P false (q+P+3+(m-h)+(if f then 1 else 0)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P x R L U3 Pl Rp Ln (_ & _ & _ & X & _) Fit E Far J Q V A.
 assert (Mid:forall y K,y<=limit P -> (x<tollL P)%Z -> lin3e675_drop.dropAt d x K -> (BQ y<=Z.of_N (6*LpF K))%Z).
 { intros y K Y _ (D1 & D2 & _). pose proof (Far y Y) as Y1. rewrite N2Z.inj_mul,LpF_eq. change (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z in D2.
   rewrite (lin3e108_end.UKg_gen K (proj1 D1)),lin3e108_end.UKg_C in D2. fold (tollL P) in D2. lia. }
 destruct (lin3f80_f26_generic.visit_read false mg R d r f 3 u m q s L ltac:(unfold lin3e675_zero.fitsRow;fold h;left;lia) Fit Q V
   (fun C=>False_ind _ (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ (proj2 E) C)))
   (fun _=>conj Ln (conj (proj1 E) (conj X (conj Mid (fun y=>lin3f56_lean.lean_general d r 3 Pl Rp (le_n _) u y U3))))) A) as (o & l & e & Run & M & D).
 rewrite (lin3f80_f26_generic.tight_no d r u m (or_introl J)),Bool.andb_false_r in M. exists o,l,e. exact (conj Run (conj M D)).
Qed.
Local Notation P4 := (upperP 4).
Lemma limit_big P : 15*1000<=P -> 400*1000<=limit P.
Proof.
 intro H. unfold limit. rewrite Nat.pow_2_r. lia.
Qed.
Lemma size4 : 15*1000<=P4<=16*1000.
Proof. split;apply Nat.leb_le;vm_compute;reflexivity. Qed.
Local Opaque upperP lowD lin3h15_e504_hist.due p4 BQ AP tollL.
End J4_r7.
