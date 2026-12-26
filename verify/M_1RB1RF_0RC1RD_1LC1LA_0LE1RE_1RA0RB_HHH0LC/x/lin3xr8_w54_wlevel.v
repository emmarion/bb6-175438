(* lin3xr8_w54_wlevel: lin3w54_wlevel WITH THE BASE WIDTH A PARAMETER (class lin3xr8_width.Width). Written by work/lin3xr8/gen.py: only the items that depend on the width, text unchanged; the rest is imported from lin3w54_wlevel. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e227_relay lin3e227_upper lin3e257_measured lin3e259_index lin3e35_kap lin3e38_lvl lin3e41_fin lin3e41_tow lin3e456_mar lin3e504_hist lin3e565_tail lin3e566_law lin3e570_row lin3e572_depth lin3e572_real lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e720_land lin3e756_wide lin3e765_back lin3e766_roll lin3e767_back lin3e767_law lin3e772_index lin3e772_test lin3e774_residue lin3e777_child lin3e777_choice lin3e777_step lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e83_law lin3e9_unit lin3f01_guard lin3f10_guard lin3f27_fold lin3f27_link lin3f34_rows lin3i04_ten lin3i08_join lin3i22_rear lin3i42_link lin3i42_low lin3i48_level lin3i48_shape lin3i49_final lin3i49_form lin3i49_rows lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_grow lin3v08_fold lin3v10_fold lin3v10_gen lin3v11_tielevel lin3v13_scan lin3v14_cross lin3v14_face lin3v14_size lin3v15_root lin3w03_size lin3w11_rows lin3w11_size lin3w12_guards lin3w12_rowg lin3w48_c_w11_tests lin3xr8_w48_c_w11_tests lin3w48_c_w12_level lin3xr8_w48_c_w12_level lin3w48_c_w16_fold lin3xr8_w48_c_w16_fold lin3w48_c_w17_two lin3xr8_w48_c_w17_two lin3w48_c_w18_pinch lin3xr8_w48_c_w18_pinch lin3w48_c_w18_two lin3xr8_w48_c_w18_two lin3w54_cross lin3w54_face lin3w54_spent lin3w54_third.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_train.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e259_index lin3e695_law.
From L3 Require Import lin3e653_find lin3e695_law lin3e671_law.
From L3 Require Import lin3e668_law lin3e786_switch lin3e720_land lin3f10_guard.
From L3 Require Import lin3e41_fin lin3e653_start lin3e565_tail lin3e570_row lin3e714_train.
From L3 Require Import lin3e766_roll.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e227_relay lin3e696_law lin3e671_law lin3e786_switch lin3e137_cnt lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3f01_guard.
From L3 Require Import lin3e705_end lin3f01_guard lin3f10_guard lin3e659_bound lin3e716_iter lin3e504_hist lin3e714_train lin3e696_law lin3e695_law lin3e653_find.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e786_switch lin3e668_law.
From L3 Require Import lin3f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3e767_back lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3e584_row lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3e137_cnt lin3e705_end lin3e777_choice lin3e777_step lin3e767_law.
From L3 Require Import lin3e570_row lin3f27_link lin3e659_bound lin3e716_iter lin3e566_law lin3e41_fin lin3e572_real lin3e765_back lin3e767_back lin3f34_rows lin3f27_fold lin3e653_site lin3e653_find lin3e653_start lin3e565_tail.
From L3 Require Import lin3i04_ten lin3e566_law lin3w11_rows lin3w48_c_w11_tests lin3xr8_w48_c_w11_tests lin3w48_c_w12_level lin3xr8_w48_c_w12_level.
From L3 Require lin3xr8_width.
From L3 Require Import lin3w54_wlevel.
Section WidthS.
Context {wdt:lin3xr8_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg limitAt fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation indexAge := lin3e765_back.indexAge.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation gfront := lin3i42_link.gfront.
Local Notation rowsE := lin3w54_face.rowsE.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Opaque safeT zeroT highT.
Definition evenRowT k j (U M X:Z) : bool :=
 (safeT k j (U-1) X && lin3xr8_w48_c_w18_two.over3T k j U (U/2) X && lin3xr8_w48_c_w17_two.underT k j U (U/2) X
  && highT k j (U+1) ((U+1)/2) X && highT k j (U+1) ((U+1)/2-2) X && zeroT k j (M-1) X
  && (U mod 4=?2) && (U+2<=?M) && (2*(16*Z.of_nat k+80)<=?U))%Z%bool.
Local Opaque lin3xr8_w48_c_w18_two.over3T lin3xr8_w48_c_w17_two.underT.
Local Transparent lin3f27_link.rowGrow.
Lemma even_low k j U M X : evenRowT k j U M X=true -> (9<=U)%Z.
Proof. unfold evenRowT. rewrite !Bool.andb_true_iff. intros (_ & H). apply Z.leb_le in H. lia. Qed.
Theorem even_row k j d r U M X u m : 7<=k -> isRow k j d r -> pK k=X -> Z.of_nat u=U -> Z.of_nat m=M -> evenRowT k j U M X=true ->
 (exists h,u=S h /\ safeN k j h) /\ u mod 4=2 /\ S u<m /\ 2*(16*k+80)<=u /\
 (4^Z.of_nat (dP d)<=4*rowPrice d r u)%Z /\ (15*lin3e772_index.chargeAt (dP d) (rowPrice d r u)<=352*4^Z.of_nat (dP d))%Z /\
 (rowPrice d r u<=AP (dP d))%Z /\ (rowPrice d r u<tollL (dP d))%Z /\
 (tollL (dP d)<=rowPrice d r (S u))%Z /\ wideMarker d r (S u)+2<=S u/2 /\ 0<wideMarker d r (m-1).
Proof.
 intros K R EX EU EM T. unfold evenRowT in T. repeat rewrite Bool.andb_true_iff in T.
 destruct T as ((((((((T1 & T2) & T3) & T4) & T5) & T6) & T7) & T8) & T9).
 apply Z.eqb_eq in T7. apply Z.leb_le in T8. apply Z.leb_le in T9.
 destruct u as [|h];[exfalso;lia|].
 pose proof (lin3w11_rows.half_le (S h)) as Hf. pose proof (lin3w11_rows.half_le (S (S h))) as Hf2.
 assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 assert (E3:Z.of_nat (S (S h)/2)=((U+1)/2)%Z) by (rewrite Nat2Z.inj_div;f_equal;lia).
 assert (M2:S h mod 4=2) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,EU;exact T7).
 assert (Q:4<=S (S h)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (lin3w48_c_w18_two.row_over3 k j _ _ (S h) (S h/2) K R Hf (lin3xr8_w48_c_w18_two.over3_test k j (S h) (S h/2) _ _ X K EX EU E2 Hf T2)) as Ov.
 destruct (lin3w48_c_w17_two.row_under k j _ _ (S h) (S h/2) K R Hf (lin3xr8_w48_c_w17_two.under_test k j (S h) (S h/2) _ _ X K EX EU E2 Hf T3)) as (Ch & Cap & Tl).
 split;[exists h;split;[reflexivity|exact (safe_test k j h (U-1)%Z X K EX ltac:(lia) T1)]|].
 split;[exact M2|]. split;[lia|]. split;[lia|]. split;[exact Ov|]. split;[exact Ch|]. split;[exact Cap|]. split;[exact Tl|]. split.
 { apply (row_paid k j _ _ (S (S h)) K R). exact (high_test k j (S (S h)) (S (S h)/2) (U+1)%Z ((U+1)/2)%Z X K EX ltac:(lia) E3 Hf2 T4). }
 split.
 { apply (row_back k j _ _ (S (S h)) (S (S h)/2-2) K R);[lia|].
   exact (high_test k j (S (S h)) (S (S h)/2-2) (U+1)%Z ((U+1)/2-2)%Z X K EX ltac:(lia) ltac:(rewrite <-E3;lia) ltac:(lia) T5). }
 apply (row_wide k j _ _ (m-1) K R);[lia|]. exact (zero_test k j (m-1) (M-1)%Z X K EX ltac:(lia) T6).
Qed.
Theorem thirdSpent_ok k U3 M X : 7<=k -> pK k=X -> Z.of_nat (thirdLength (horizonX k))=M -> evenRowT k 1 U3 M X=true ->
 Z.of_nat (horizonY k)=U3 /\ lin3w54_third.thirdSpent k.
Proof.
 intros K EX EM T. pose proof (even_low _ _ _ _ _ T) as L9.
 destruct (even_row k 1 _ _ U3 M X (Z.to_nat U3) _ K (row_third k K) EX ltac:(lia) EM T) as ((h & Eh & S0) & M4 & J & B & Ov & Ch & Cap & Tl & Pd & Ma & Mb).
 rewrite Eh in *. set (d:=d4K k 0 0 0) in *. set (r:=thirdValue k 0) in *.
 destruct (computed_third k K) as (_ & L & Q).
 assert (Lo:(h<horizonY k)%nat) by (apply (proj1 (Q h ltac:(lia)));exact (third_safe k h K S0)).
 assert (Up:~(S h<horizonY k)%nat).
 { intro J2. pose proof (limit_spec d r (thirdLength (horizonX k))) as (_ & _ & Pr).
   change (limitAt d r (thirdLength (horizonX k))) with (horizonY k) in Pr. specialize (Pr (S h) J2).
   change (dM d) with ((4^Z.of_nat (PL k 3)-(12*Z.of_nat (PL k 3)+16))/4)%Z in Pr. change (dP d) with (PL k 3) in Ov.
   pose proof (Nat2Z.is_nonneg (PL k 3)) as P0.
   pose proof (Z.mul_div_le (4^Z.of_nat (PL k 3)-(12*Z.of_nat (PL k 3)+16)) 4 ltac:(lia)) as Dv.
   revert Pr Ov P0 Dv. generalize (rowPrice d r (S h)) ((4^Z.of_nat (PL k 3)-(12*Z.of_nat (PL k 3)+16))/4)%Z (4^Z.of_nat (PL k 3))%Z (Z.of_nat (PL k 3)).
   clear. intros. lia. }
 assert (E:horizonY k=S h) by lia. split;[rewrite E;lia|].
 unfold lin3w54_third.thirdSpent. cbv zeta. rewrite E. fold d r. change (dP d) with (PL k 3) in *.
 split;[exact M4|]. split;[exact J|]. split;[lia|]. split;[exact Tl|]. split;[exact Cap|].
 split;[unfold lin3e774_residue.scale;exact Ch|]. split;[exact Pd|exact (conj Ma Mb)].
Qed.
Local Opaque evenRowT.
Definition levelE k z (X F U2 U3 U4:Z) us : bool :=
 (cutT k 0 U2 (F+1) X && bigT k U2 && evenRowT k 1 U3 ((U2-9)/4) X && cutT k 2 U4 ((U3-9)/4) X && bigT k U4
  && List.forallb (aboveT k X U4 us) (List.seq 0 z) && (Z.of_nat k<=?1000000))%Z%bool.
Section Level.
Variables (k z:nat) (X F U2 U3 U4:Z) (us:list Z).
Hypothesis K : 7<=k.
Hypothesis Kz : k=z+7.
Hypothesis EX : pK k=X.
Hypothesis EF : Z.of_nat (finalK k)=F.
Hypothesis T : levelE k z X F U2 U3 U4 us=true.
Lemma partsE : cutT k 0 U2 (F+1)%Z X=true /\ bigT k U2=true /\ evenRowT k 1 U3 ((U2-9)/4)%Z X=true /\
 cutT k 2 U4 ((U3-9)/4)%Z X=true /\ bigT k U4=true /\ (forall i,i<z -> aboveT k X U4 us i=true) /\ (Z.of_nat k<=1000000)%Z.
Proof.
 pose proof T as H. unfold levelE in H. repeat rewrite Bool.andb_true_iff in H.
 destruct H as ((((((A & B) & C) & E) & G) & I) & J). apply Z.leb_le in J.
 repeat (split;[assumption|]). split;[|exact J]. intros i Hi. rewrite List.forallb_forall in I. apply I. apply List.in_seq. lia.
Qed.
Lemma cutT_lowE j U M : cutT k j U M X=true -> (9<=U)%Z.
Proof. unfold cutT. repeat rewrite Bool.andb_true_iff. intros (((((_ & _) & _) & _) & H) & _). apply Z.leb_le. exact H. Qed.
Lemma big_atE u U : Z.of_nat u=U -> bigT k U=true -> 2*(16*k+80)<=u.
Proof. intros E B. unfold bigT in B. apply Z.leb_le in B. lia. Qed.
Lemma row2E : Z.of_nat (horizonX k)=U2 /\ lin3e786_switch.secondToll k=true /\ lin3e786_test.secondOK k=true /\
 forall fr,freeAt 10 (lin3i48_shape.secondRow k) (fr,3) (frontOf (slotOf U2),3).
Proof.
 destruct partsE as (P & B & _). pose proof (cutT_lowE _ _ _ P) as Lo.
 destruct (cut_facts k 0 (Z.to_nat U2) (S (finalK k)) U2 (F+1)%Z X K EX ltac:(lia) ltac:(lia) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (second_cut k h K S0 H1) as (Eu & _ & Tl & Ok). rewrite <-Eh in Eu.
 assert (V2:Z.of_nat (horizonX k)=U2) by (rewrite Eu;lia).
 split;[exact V2|]. split;[exact Tl|]. split;[exact Ok|]. intro fr.
 pose proof (row_second k K) as R. pose proof (row_paid k 0 _ _ (S h) K R H1) as Pd. rewrite <-Eh,<-Eu in Pd.
 destruct (cut_marks k 0 _ _ (horizonX k) (S (finalK k)) h K R ltac:(congruence) H2 H3 Zr ltac:(rewrite Eu;exact N) ltac:(rewrite Eu;exact J)) as (Ma & Mb).
 destruct (slot_at _ _ V2 ltac:(rewrite Eu;exact N)) as (Sl & Es).
 exact (lin3w12_rowg.cut_two k 10 fr _ _ K ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Sl Es ltac:(rewrite Eu;exact J)
   ltac:(pose proof (big_atE _ _ V2 B);lia) Pd Ma Mb).
Qed.
Lemma row3E : Z.of_nat (horizonY k)=U3 /\ lin3w54_third.thirdSpent k /\
 forall fr,freeAt 11 (lin3f34_rows.paidRow k) (fr,3) (F1,3).
Proof.
 destruct partsE as (P2 & _ & P & _). pose proof (cutT_lowE _ _ _ P2) as Lo2. destruct row2E as (V2 & _).
 destruct (thirdSpent_ok k U3 _ X K EX (length_at _ _ V2 ltac:(lia)) P) as (V & O).
 split;[exact V|]. split;[exact O|]. intro fr.
 exact (lin3w54_spent.spent_free k K O 11 fr ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia)).
Qed.
Lemma row4E : Z.of_nat (fourthAge k)=U4 /\ lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) /\
 forall fr,freeAt 12 (lin3i48_shape.fourthRow k) (fr,3) (frontOf (slotOf U4),3).
Proof.
 destruct partsE as (_ & _ & P3 & P & B & _). pose proof (cutT_lowE _ _ _ P) as Lo. pose proof (even_low _ _ _ _ _ P3) as Lo3. destruct row3E as (V3 & _).
 destruct (cut_facts k 2 (Z.to_nat U4) (thirdLength (horizonY k)) U4 ((U3-9)/4)%Z X K EX ltac:(lia) (length_at _ _ V3 ltac:(lia)) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (fourth_cut k h K ltac:(rewrite <-Eh;exact J) S0 H1) as (Eu & Pd). rewrite <-Eh in Eu,Pd. rewrite <-Eu in Pd.
 assert (V4:Z.of_nat (fourthAge k)=U4) by (rewrite Eu;lia).
 pose proof (row_profile k 0 K ltac:(lia)) as R.
 split;[exact V4|]. split.
 { unfold lin3i48_shape.fourthRow,lin3i48_shape.rowOK,lin3i48_shape.cutOK. cbv zeta. right. rewrite (proj1 (proj2 (proj2 (proj2 R)))). exact Pd. }
 intro fr.
 destruct (cut_marks k 2 _ _ (fourthAge k) _ h K R ltac:(congruence) H2 H3 Zr ltac:(rewrite Eu;exact N) ltac:(rewrite Eu;exact J)) as (Ma & Mb).
 destruct (slot_at _ _ V4 ltac:(rewrite Eu;exact N)) as (Sl & Es).
 exact (lin3w12_rowg.cut_four k z 12 fr _ _ Kz ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Sl Es ltac:(rewrite Eu;exact J)
   ltac:(pose proof (big_atE _ _ V4 B);lia) Pd Ma Mb).
Qed.
Lemma row_upE i : i<z -> Z.of_nat (indexAge k i)=markZ U4 us i ->
 Z.of_nat (limitAt (profile k (S i)) (amount k (S i)) (indexAge k i))=List.nth i us 0%Z /\ 9<=limitAt (profile k (S i)) (amount k (S i)) (indexAge k i) /\
 lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i) /\ freeAt (13+Z.of_nat i)%Z (lin3i48_shape.aboveRow k i) (fronts U4 us i,3) (fronts U4 us (S i),3).
Proof.
 intros Hi EM. destruct partsE as (_ & _ & _ & _ & _ & A & Kb). specialize (A i Hi). unfold aboveT in A. cbv zeta in A.
 cbn [fronts]. cbv zeta. set (U:=List.nth i us 0%Z) in *. apply Bool.andb_true_iff in A. destruct A as (N9 & A). apply Z.leb_le in N9.
 assert (R0:lin3f10_guard.rOK (13+Z.of_nat i)) by (unfold lin3f10_guard.rOK;clear - Hi Kz Kb;lia).
 assert (R1:lin3f10_guard.rOK (13+Z.of_nat i+1)) by (unfold lin3f10_guard.rOK;clear - Hi Kz Kb;lia).
 destruct (U<?markZ U4 us i)%Z eqn:Cut.
 - apply Bool.andb_true_iff in A. destruct A as (P & B). cbn [negb andb].
   destruct (cut_facts k (S (S (S i))) (Z.to_nat U) (indexAge k i) U (markZ U4 us i) X K EX ltac:(lia) EM P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
   destruct (profile_cut k (S i) (indexAge k i) h K ltac:(lia) ltac:(lia) ltac:(rewrite <-Eh;exact J) S0 H1) as (Eu & Pd). rewrite <-Eh in Eu,Pd.
   pose proof (row_profile k (S i) K ltac:(lia)) as R. rewrite <-(proj1 (proj2 (proj2 (proj2 R)))) in Pd.
   assert (VU:Z.of_nat (Z.to_nat U)=U) by lia.
   split;[rewrite Eu;exact VU|]. split;[rewrite Eu;exact N|]. split.
   { unfold lin3i48_shape.aboveRow,lin3i48_shape.rowOK,lin3i48_shape.cutOK. cbv zeta. right. rewrite Eu. exact Pd. }
   destruct (cut_marks k _ _ _ (Z.to_nat U) _ h K R Eh H2 H3 Zr N J) as (Ma & Mb). destruct (slot_at _ _ VU N) as (Sl & Es).
   exact (lin3w12_guards.cut_free k i (Z.to_nat U) (indexAge k i) _ _ _ _ ltac:(lia) eq_refl Eu R0 R1 Sl Es J
     ltac:(pose proof (big_atE _ _ VU B);lia) Pd Ma Mb).
 - repeat rewrite Bool.andb_true_iff in A. destruct A as (Q & S0). apply Z.eqb_eq in Q.
   assert (EU:Z.of_nat (indexAge k i)=U) by congruence.
   assert (L:limitAt (profile k (S i)) (amount k (S i)) (indexAge k i)=indexAge k i).
   { exact (profile_tie k (S i) (indexAge k i) (indexAge k i-1) K ltac:(lia) ltac:(lia) (safe_test k (S (S (S i))) (indexAge k i-1) (U-1)%Z X K EX ltac:(lia) S0)). }
   assert (N:9<=indexAge k i) by lia. destruct (slot_at _ _ EU N) as (Sl & Es).
   split;[rewrite L;exact EU|]. split;[rewrite L;exact N|]. split.
   { unfold lin3i48_shape.aboveRow,lin3i48_shape.rowOK,lin3i48_shape.cutOK. cbv zeta. left. exact L. }
   cbn [negb andb]. destruct (fronts U4 us i) eqn:Ef;cbn [isF1].
   + exact (lin3w12_guards.tie_free k i (indexAge k i) _ FE (thirdLength (indexAge k i)) (slotOf U) ltac:(clear - Hi Kz;lia) eq_refl L R0 R1 Sl Es ltac:(discriminate)).
   + exact (lin3w12_guards.tie_free_F1 k i (indexAge k i) _ (thirdLength (indexAge k i)) (slotOf U) ltac:(clear - Hi Kz;lia) eq_refl L R0 R1 Sl Es).
   + exact (lin3w12_guards.tie_free k i (indexAge k i) _ FV (thirdLength (indexAge k i)) (slotOf U) ltac:(clear - Hi Kz;lia) eq_refl L R0 R1 Sl Es ltac:(discriminate)).
Qed.
Lemma agesE i : i<z -> Z.of_nat (indexAge k i)=markZ U4 us i.
Proof.
 induction i as [|i IH];intro Hi.
 - destruct row4E as (V4 & _). destruct partsE as (_ & _ & _ & P & _). pose proof (cutT_lowE _ _ _ P).
   exact (length_at _ _ V4 ltac:(lia)).
 - destruct (row_upE i ltac:(lia) (IH ltac:(lia))) as (V & N & _). rewrite lin3i04_ten.index_step. exact (length_at _ _ V N).
Qed.
Lemma above_atE i : i<z ->
 Z.of_nat (limitAt (profile k (S i)) (amount k (S i)) (indexAge k i))=List.nth i us 0%Z /\
 lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i) /\ freeAt (13+Z.of_nat i)%Z (lin3i48_shape.aboveRow k i) (fronts U4 us i,3) (fronts U4 us (S i),3).
Proof. intro Hi. destruct (row_upE i Hi (agesE i Hi)) as (A & _ & B). exact (conj A B). Qed.
Lemma retry_okE d r u m v (i:nat) : lin3i48_shape.rowOK (d,r,u,m,v) -> lin3e766_roll.retryTest d r i m u.
Proof. intros [E|H] J;[exfalso;lia|right;exact H]. Qed.
Lemma above_testsE i : i<=z -> lin3e767_back.aboveTests k i.
Proof.
 induction i as [|i IH];intro Hi.
 - destruct row4E as (_ & O & _). exact (retry_okE _ _ _ _ _ 3 O).
 - split;[exact (IH ltac:(lia))|]. destruct (above_atE i ltac:(lia)) as (_ & O & _). exact (retry_okE _ _ _ _ _ _ O).
Qed.
Theorem level_entryE : lin3e785_join.entryPrices k z lin3e756_wide.Inner.
Proof.
 unfold lin3e785_join.entryPrices,lin3e777_step.switchPrices,lin3e767_law.AbovePrices,lin3e777_choice.thirdSwitch.
 replace (k-7-z) with 0 by lia.
 split;[split;[exact (above_testsE z (le_n _))|exact Logic.I]|]. intros _.
 destruct row3E as (_ & S3 & _). destruct S3 as (_ & _ & _ & _ & _ & Ch & _).
 unfold lin3e777_child.switchBand,lin3e772_test.excessPrice.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (PL k 3)) ltac:(lia) ltac:(lia)). unfold lin3e774_residue.scale in *. lia.
Qed.
Theorem level_rowsE fr : lin3w03_size.rowsAll2 10 (Pnx (upperP k)) (fr,3) (rowsE k z) (rowFsE U2 U4 us z).
Proof.
 destruct row2E as (_ & _ & _ & A). destruct row3E as (_ & _ & B). destruct row4E as (_ & _ & C).
 exact (rows_all2E k z _ _ (fun i=>(fronts U4 us i,3)) (fr,3) K (A _) (B _) (C _) (fun i Hi=>proj2 (proj2 (above_atE i Hi)))).
Qed.
End Level.
Theorem shape_ofE n z X F U2 U3 U4 us : 7<=level n -> level n=z+7 -> pK (level n)=X -> Z.of_nat (finalK (level n))=F ->
 levelE (level n) z X F U2 U3 U4 us=true -> lin3w54_face.shapeE n z.
Proof.
 intros K Kz EX EF T. unfold lin3w54_face.shapeE. cbv zeta.
 destruct (row3E _ z X F U2 U3 U4 us K Kz EX EF T) as (_ & S3 & _). destruct (row4E _ z X F U2 U3 U4 us K Kz EX EF T) as (_ & O4 & _).
 split;[exact S3|]. split;[exact O4|]. intros i Hi. exact (proj1 (proj2 (above_atE _ z X F U2 U3 U4 us K Kz EX EF T i Hi))).
Qed.
Theorem entry_ofE n z X F U2 U3 U4 us : 7<=level n -> level n=z+7 -> pK (level n)=X -> Z.of_nat (finalK (level n))=F ->
 levelE (level n) z X F U2 U3 U4 us=true -> lin3e696_law.rootCase (level n) (rootDate (level n)) -> lin3i48_level.entryW n z.
Proof.
 intros K Kz EX EF T Rc. unfold lin3i48_level.entryW. cbv zeta.
 split;[exact (level_entryE _ z X F U2 U3 U4 us K Kz EX EF T)|]. split;[|exact Rc].
 exact (proj1 (proj2 (proj2 (row2E _ z X F U2 U3 U4 us K Kz EX EF T)))).
Qed.
Theorem first_guards_twoE n z X F U2 U3 U4 us :
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let qe:=lin3v14_cross.qeCrossF n in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in let gs:=lin3f27_fold.rowsGrow (rowsE k z) in
 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (finalK k)=F -> levelE k z X F U2 U3 U4 us=true -> fronts U4 us z=F1 ->
 lin3e695_law.rootFirst k C -> 2*(8*k+64)<=C -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3w54_face.guardsE n z FE qe (S q) (mk2 C) (qe-(2*(3+z)+1)) qe (qe+gr+gs) (rowFsE U2 U4 us z).
Proof.
 intros k q C qe gr gs K Kz EX EF T Fl First Big Lq.
 destruct (row3E k z X F U2 U3 U4 us K Kz EX EF T) as (_ & S3 & _).
 pose proof (grow_le k z K S3) as GL. fold gs in GL.
 destruct (lin3w48_c_w18_pinch.root_front k C K (lin3e671_law.root_date k K) ltac:(clear - Big K;lia)) as (f & Fr).
 apply (guards_freeE n z FE qe (rowFsE U2 U4 us z) Kz First Big Lq).
 - discriminate.
 - destruct (lin3w11_size.stop_sizes n z qe (S (18+4*q)) (S q) Kz) as (A1 & A2 & A3).
   + fold k q. clear. lia.
   + fold k q. lia.
   + unfold qe,lin3v14_cross.qeCrossF. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia.
   + unfold qe,lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia.
   + fold k q C in A1,A2,A3. fold gr in A2,A3. fold k in GL. fold k. fold q C. fold gr gs. split;[exact A1|]. split;lia.
 - fold k C. rewrite Fr. exact (level_rowsE k z X F U2 U3 U4 us K Kz EX EF T f).
 - apply last_frontE. exact Fl.
Qed.
Theorem fold_two_first_stepE n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3e695_law.rootFirst k C -> C<=q -> 2*(8*k+64)<=C ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelE k z X F U2 U3 U4 us=true ->
 fronts U4 us z=F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q C Kz K4 Z1 Zb Stop Ar First Cq Big EX EF T Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 destruct (lin3w48_c_w16_fold.stop_facts n z Kz Stop Ar) as (Tg & Room & Cnt & Gt & En & Nen & U4' & Lq).
 destruct (row2E k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 destruct (row3E k z X F U2 U3 U4 us K Kz EX EF T) as (_ & S3 & _).
 assert (Q1:PK k+3+turnsLeft (S n) (S (18+4*q))*(PK k+3)<=lin3v14_cross.qeCrossF n).
 { unfold lin3v14_cross.qeCrossF. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia. }
 assert (Q2:lin3v14_cross.qeCrossF n<=lin3e456_mar.sweep_size (S n)+4*PK k+11+turnsLeft (S n) (S (18+4*q))*(PK k+3)+2*q+20).
 { unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia. }
 destruct (lin3w48_c_w16_fold.occ_sizes n z _ (S (18+4*q)) Kz ltac:(fold k q;clear;lia) Q1 Q2) as (_ & _ & _ & Lim).
 pose proof (first_guards_twoE n z X F U2 U3 U4 us K Kz EX EF T Fl First Big Lq) as Gd.
 exact (lin3w54_cross.cross_two_step_foldE n0 z src _ _ _ _ Kz K4 Z1 Zb Stop Tg Room Cnt Ar Gt En Nen U4' Lim (fun _=>Lq)
   (conj First (conj Cq (conj Tl (lin3v10_gen.horizon_call k K))))
   (entry_ofE n z X F U2 U3 U4 us K Kz EX EF T (or_introl First))
   (shape_ofE n z X F U2 U3 U4 us K Kz EX EF T)
   Gd (front_crossFE n z _ _ _ _ _ Kz S3 Gd) Start Nx).
Qed.
End WidthS.
