(* lin3ya0_z_w48_c_w36_test: lin3w48_c_w36_test, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e11_dom lin3e227_upper lin3e38_lvl lin3e41_fin lin3e41_tow lin3e565_tail lin3e566_law lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e659_bound lin3e756_wide lin3e765_back lin3e766_roll lin3e767_back lin3e767_law lin3e768_choose lin3e777_choice lin3e777_step lin3e785_join lin3e83_law lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3i04_ten lin3i48_shape lin3w11_rows lin3w12_guards lin3xs6_z_w12_guards lin3w12_rowg lin3xs6_z_w12_rowg lin3w36_third lin3xs6_z_w36_third lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w17_two lin3ya0_z_w48_c_w17_two lin3w48_c_w18_two lin3ya0_z_w48_c_w18_two.
From L3 Require Import lin3e785_join lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e653_find.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard.
From L3 Require Import lin3e41_fin lin3e653_start lin3e565_tail lin3e570_row.
From L3 Require Import lin3e766_roll.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e83_law.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e653_find.
From L3 Require Import lin3e38_lvl lin3e653_start.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3e768_choose lin3e785_join lin3e756_wide lin3e767_back lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e584_row lin3e777_choice lin3e777_step lin3e767_law.
From L3 Require Import lin3e570_row lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e566_law lin3e41_fin lin3e768_choose lin3e765_back lin3e767_back lin3e653_site lin3e653_find lin3e653_start lin3e565_tail.
From L3 Require Import lin3i04_ten lin3e566_law lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w36_test.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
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
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg limitAt fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation indexAge := lin3e765_back.indexAge.
Local Notation freeAt := lin3xs6_z_w12_guards.freeAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Opaque safeT zeroT highT.
Definition oddRowT k j (U M X:Z) : bool :=
 (safeT k j (U-1) X && lin3ya0_z_w48_c_w18_two.over3T k j U (U/2) X && lin3ya0_z_w48_c_w17_two.underT k j U (U/2) X
  && highT k j (U+1) ((U+1)/2) X && highT k j (U+1) ((U+1)/2-2) X && zeroT k j (M-1) X
  && (U mod 2=?1) && (U+2<=?M) && (2*(16*Z.of_nat k+80)<=?U))%Z%bool.
Local Opaque lin3ya0_z_w48_c_w18_two.over3T lin3ya0_z_w48_c_w17_two.underT.
Lemma odd_low k j U M X : oddRowT k j U M X=true -> (9<=U)%Z.
Proof. unfold oddRowT. rewrite !Bool.andb_true_iff. intros (_ & H). apply Z.leb_le in H. lia. Qed.
Theorem odd_row k j d r U M X u m : 7<=k -> isRow k j d r -> pK k=X -> Z.of_nat u=U -> Z.of_nat m=M -> oddRowT k j U M X=true ->
 (exists h,u=S h /\ safeN k j h) /\ u mod 2=1 /\ S u<m /\ 2*(16*k+80)<=u /\
 (4^Z.of_nat (dP d)<=4*rowPrice d r u)%Z /\ (rowPrice d r u<=AP (dP d))%Z /\ (rowPrice d r u<tollL (dP d))%Z /\
 (tollL (dP d)<=rowPrice d r (S u))%Z /\ wideMarker d r (S u)+2<=S u/2 /\ 0<wideMarker d r (m-1).
Proof.
 intros K R EX EU EM T. unfold oddRowT in T. repeat rewrite Bool.andb_true_iff in T.
 destruct T as ((((((((T1 & T2) & T3) & T4) & T5) & T6) & T7) & T8) & T9).
 apply Z.eqb_eq in T7. apply Z.leb_le in T8. apply Z.leb_le in T9.
 destruct u as [|h];[exfalso;lia|].
 pose proof (lin3w11_rows.half_le (S h)) as Hf. pose proof (lin3w11_rows.half_le (S (S h))) as Hf2.
 assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 assert (E3:Z.of_nat (S (S h)/2)=((U+1)/2)%Z) by (rewrite Nat2Z.inj_div;f_equal;lia).
 assert (M2:S h mod 2=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,EU;exact T7).
 assert (Q:4<=S (S h)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (lin3w48_c_w18_two.row_over3 k j _ _ (S h) (S h/2) K R Hf (lin3ya0_z_w48_c_w18_two.over3_test k j (S h) (S h/2) _ _ X K EX EU E2 Hf T2)) as Ov.
 destruct (lin3w48_c_w17_two.row_under k j _ _ (S h) (S h/2) K R Hf (lin3ya0_z_w48_c_w17_two.under_test k j (S h) (S h/2) _ _ X K EX EU E2 Hf T3)) as (_ & Cap & Tl).
 split;[exists h;split;[reflexivity|exact (safe_test k j h (U-1)%Z X K EX ltac:(lia) T1)]|].
 split;[exact M2|]. split;[lia|]. split;[lia|]. split;[exact Ov|]. split;[exact Cap|]. split;[exact Tl|]. split.
 { apply (row_paid k j _ _ (S (S h)) K R). exact (high_test k j (S (S h)) (S (S h)/2) (U+1)%Z ((U+1)/2)%Z X K EX ltac:(lia) E3 Hf2 T4). }
 split.
 { apply (row_back k j _ _ (S (S h)) (S (S h)/2-2) K R);[lia|].
   exact (high_test k j (S (S h)) (S (S h)/2-2) (U+1)%Z ((U+1)/2-2)%Z X K EX ltac:(lia) ltac:(rewrite <-E3;lia) ltac:(lia) T5). }
 apply (row_wide k j _ _ (m-1) K R);[lia|]. exact (zero_test k j (m-1) (M-1)%Z X K EX ltac:(lia) T6).
Qed.
Theorem thirdOdd_ok k U3 M X : 7<=k -> pK k=X -> Z.of_nat (thirdLength (horizonX k))=M -> oddRowT k 1 U3 M X=true ->
 Z.of_nat (horizonY k)=U3 /\ lin3w36_third.thirdOdd k.
Proof.
 intros K EX EM T. pose proof (odd_low _ _ _ _ _ T) as L9.
 destruct (odd_row k 1 _ _ U3 M X (Z.to_nat U3) _ K (row_third k K) EX ltac:(lia) EM T) as ((h & Eh & S0) & Od & J & B & Ov & Cap & Tl & Pd & Ma & Mb).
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
 unfold lin3w36_third.thirdOdd. cbv zeta. rewrite E. fold d r. change (dP d) with (PL k 3) in *.
 split;[exact Od|]. split;[exact J|]. split;[lia|]. split;[exact Cap|]. split;[exact Tl|]. split;[exact Pd|exact (conj Ma Mb)].
Qed.
Local Opaque oddRowT.
Definition restU k z (X U2 U3 U4:Z) us : bool :=
 ((9<=?U2) && oddRowT k 1 U3 ((U2-9)/4) X && cutT k 2 U4 ((U3-9)/4) X && bigT k U4
  && List.forallb (aboveT k X U4 us) (List.seq 0 z) && (Z.of_nat k<=?Z.of_nat k))%Z%bool.
Section Level.
Variables (k z:nat) (X U2 U3 U4:Z) (us:list Z).
Hypothesis K : 7<=k.
Hypothesis Kz : k=z+7.
Hypothesis EX : pK k=X.
Hypothesis E2 : Z.of_nat (horizonX k)=U2.
Hypothesis T : restU k z X U2 U3 U4 us=true.
Lemma parts : (9<=U2)%Z /\ oddRowT k 1 U3 ((U2-9)/4)%Z X=true /\
 cutT k 2 U4 ((U3-9)/4)%Z X=true /\ bigT k U4=true /\ (forall i,i<z -> aboveT k X U4 us i=true) /\ (Z.of_nat k<=Z.of_nat k)%Z.
Proof.
 pose proof T as H. unfold restU in H. repeat rewrite Bool.andb_true_iff in H.
 destruct H as (((((A & C) & E) & G) & I) & J). apply Z.leb_le in J. apply Z.leb_le in A.
 repeat (split;[assumption|]). split;[|exact J]. intros i Hi. rewrite List.forallb_forall in I. apply I. apply List.in_seq. lia.
Qed.
Lemma big_at u U : Z.of_nat u=U -> bigT k U=true -> 2*(16*k+80)<=u.
Proof. intros E B. unfold bigT in B. apply Z.leb_le in B. lia. Qed.
Lemma row3 : Z.of_nat (horizonY k)=U3 /\ lin3e768_choose.extra k=false /\ lin3w36_third.thirdOdd k.
Proof.
 destruct parts as (Lo2 & P & _).
 destruct (thirdOdd_ok k U3 _ X K EX (length_at _ _ E2 ltac:(lia)) P) as (V & O).
 split;[exact V|]. split;[exact (lin3w36_third.extra_odd k O)|exact O].
Qed.
Lemma row4 : Z.of_nat (fourthAge k)=U4 /\ lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) /\
 forall fr,freeAt 12 (lin3i48_shape.fourthRow k) (fr,3) (frontOf (slotOf U4),3).
Proof.
 destruct parts as (_ & P3 & P & B & _). pose proof (cutT_low _ _ _ _ _ P) as Lo. pose proof (odd_low _ _ _ _ _ P3) as Lo3. pose proof (proj1 row3) as V3.
 destruct (cut_facts k 2 (Z.to_nat U4) (thirdLength (horizonY k)) U4 ((U3-9)/4)%Z X K EX ltac:(lia) (length_at _ _ V3 ltac:(lia)) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (fourth_cut k h K ltac:(rewrite <-Eh;exact J) S0 H1) as (Eu & Pd). rewrite <-Eh in Eu,Pd. rewrite <-Eu in Pd.
 assert (V4:Z.of_nat (fourthAge k)=U4) by (rewrite Eu;lia).
 pose proof (row_profile k 0 K ltac:(lia)) as R.
 split;[exact V4|]. split.
 { unfold lin3i48_shape.fourthRow,lin3i48_shape.rowOK,lin3i48_shape.cutOK. cbv zeta. right. rewrite (proj1 (proj2 (proj2 (proj2 R)))). exact Pd. }
 intro fr.
 destruct (cut_marks k 2 _ _ (fourthAge k) _ h K R ltac:(congruence) H2 H3 Zr ltac:(rewrite Eu;exact N) ltac:(rewrite Eu;exact J)) as (Ma & Mb).
 destruct (slot_at _ _ V4 ltac:(rewrite Eu;exact N)) as (Sl & Es).
 exact (lin3xs6_z_w12_rowg.cut_four k z 12 fr _ _ Kz ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Sl Es ltac:(rewrite Eu;exact J)
   ltac:(pose proof (big_at _ _ V4 B);lia) Pd Ma Mb).
Qed.
Lemma row_up i : i<z -> Z.of_nat (indexAge k i)=markZ U4 us i ->
 Z.of_nat (limitAt (profile k (S i)) (amount k (S i)) (indexAge k i))=List.nth i us 0%Z /\ 9<=limitAt (profile k (S i)) (amount k (S i)) (indexAge k i) /\
 lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i) /\ freeAt (13+Z.of_nat i)%Z (lin3i48_shape.aboveRow k i) (fronts U4 us i,3) (fronts U4 us (S i),3).
Proof.
 intros Hi EM. destruct parts as (_ & _ & _ & _ & A & Kb). specialize (A i Hi). unfold aboveT in A. cbv zeta in A.
 cbn [fronts]. cbv zeta. set (U:=List.nth i us 0%Z) in *. apply Bool.andb_true_iff in A. destruct A as (N9 & A). apply Z.leb_le in N9.
 assert (R0:lin3xs6_z_f10_guard.rOK (13+Z.of_nat i)) by (unfold lin3xs6_z_f10_guard.rOK;clear - Hi Kz Kb;lia).
 assert (R1:lin3xs6_z_f10_guard.rOK (13+Z.of_nat i+1)) by (unfold lin3xs6_z_f10_guard.rOK;clear - Hi Kz Kb;lia).
 destruct (U<?markZ U4 us i)%Z eqn:Cut.
 - apply Bool.andb_true_iff in A. destruct A as (P & B). cbn [negb andb].
   destruct (cut_facts k (S (S (S i))) (Z.to_nat U) (indexAge k i) U (markZ U4 us i) X K EX ltac:(lia) EM P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
   destruct (profile_cut k (S i) (indexAge k i) h K ltac:(lia) ltac:(lia) ltac:(rewrite <-Eh;exact J) S0 H1) as (Eu & Pd). rewrite <-Eh in Eu,Pd.
   pose proof (row_profile k (S i) K ltac:(lia)) as R. rewrite <-(proj1 (proj2 (proj2 (proj2 R)))) in Pd.
   assert (VU:Z.of_nat (Z.to_nat U)=U) by lia.
   split;[rewrite Eu;exact VU|]. split;[rewrite Eu;exact N|]. split.
   { unfold lin3i48_shape.aboveRow,lin3i48_shape.rowOK,lin3i48_shape.cutOK. cbv zeta. right. rewrite Eu. exact Pd. }
   destruct (cut_marks k _ _ _ (Z.to_nat U) _ h K R Eh H2 H3 Zr N J) as (Ma & Mb). destruct (slot_at _ _ VU N) as (Sl & Es).
   exact (lin3xs6_z_w12_guards.cut_free k i (Z.to_nat U) (indexAge k i) _ _ _ _ ltac:(lia) eq_refl Eu R0 R1 Sl Es J
     ltac:(pose proof (big_at _ _ VU B);lia) Pd Ma Mb).
 - repeat rewrite Bool.andb_true_iff in A. destruct A as (Q & S0). apply Z.eqb_eq in Q.
   assert (EU:Z.of_nat (indexAge k i)=U) by congruence.
   assert (L:limitAt (profile k (S i)) (amount k (S i)) (indexAge k i)=indexAge k i).
   { exact (profile_tie k (S i) (indexAge k i) (indexAge k i-1) K ltac:(lia) ltac:(lia) (safe_test k (S (S (S i))) (indexAge k i-1) (U-1)%Z X K EX ltac:(lia) S0)). }
   assert (N:9<=indexAge k i) by lia. destruct (slot_at _ _ EU N) as (Sl & Es).
   split;[rewrite L;exact EU|]. split;[rewrite L;exact N|]. split.
   { unfold lin3i48_shape.aboveRow,lin3i48_shape.rowOK,lin3i48_shape.cutOK. cbv zeta. left. exact L. }
   cbn [negb andb]. destruct (fronts U4 us i) eqn:Ef;cbn [isF1].
   + exact (lin3xs6_z_w12_guards.tie_free k i (indexAge k i) _ FE (thirdLength (indexAge k i)) (slotOf U) ltac:(clear - Hi Kz;lia) eq_refl L R0 R1 Sl Es ltac:(discriminate)).
   + exact (lin3xs6_z_w12_guards.tie_free_F1 k i (indexAge k i) _ (thirdLength (indexAge k i)) (slotOf U) ltac:(clear - Hi Kz;lia) eq_refl L R0 R1 Sl Es).
   + exact (lin3xs6_z_w12_guards.tie_free k i (indexAge k i) _ FV (thirdLength (indexAge k i)) (slotOf U) ltac:(clear - Hi Kz;lia) eq_refl L R0 R1 Sl Es ltac:(discriminate)).
Qed.
Lemma ages i : i<z -> Z.of_nat (indexAge k i)=markZ U4 us i.
Proof.
 induction i as [|i IH];intro Hi.
 - destruct row4 as (V4 & _). destruct parts as (_ & _ & P & _). pose proof (cutT_low _ _ _ _ _ P).
   exact (length_at _ _ V4 ltac:(lia)).
 - destruct (row_up i ltac:(lia) (IH ltac:(lia))) as (V & N & _). rewrite lin3i04_ten.index_step. exact (length_at _ _ V N).
Qed.
Lemma above_at i : i<z ->
 Z.of_nat (limitAt (profile k (S i)) (amount k (S i)) (indexAge k i))=List.nth i us 0%Z /\
 lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i) /\ freeAt (13+Z.of_nat i)%Z (lin3i48_shape.aboveRow k i) (fronts U4 us i,3) (fronts U4 us (S i),3).
Proof. intro Hi. destruct (row_up i Hi (ages i Hi)) as (A & _ & B). exact (conj A B). Qed.
Lemma retry_ok d r u m v (i:nat) : lin3i48_shape.rowOK (d,r,u,m,v) -> lin3e766_roll.retryTest d r i m u.
Proof. intros [E|H] J;[exfalso;lia|right;exact H]. Qed.
Lemma above_tests i : i<=z -> lin3e767_back.aboveTests k i.
Proof.
 induction i as [|i IH];intro Hi.
 - destruct row4 as (_ & O & _). exact (retry_ok _ _ _ _ _ 3 O).
 - split;[exact (IH ltac:(lia))|]. destruct (above_at i ltac:(lia)) as (_ & O & _). exact (retry_ok _ _ _ _ _ _ O).
Qed.
Theorem level_entry : lin3e785_join.entryPrices k z Inner.
Proof.
 unfold lin3e785_join.entryPrices,lin3e777_step.switchPrices,lin3e767_law.AbovePrices,lin3e777_choice.thirdSwitch.
 replace (k-7-z) with 0 by lia.
 split;[split;[exact (above_tests z (le_n _))|exact Logic.I]|]. intro E. pose proof (proj1 (proj2 row3)) as E3. rewrite E3 in E. discriminate E.
Qed.
Lemma fourth_facts : Z.of_nat (fourthAge k)=U4 /\ fourthAge k<thirdLength (horizonY k) /\ 9<=fourthAge k /\ 2*(16*k+80)<=fourthAge k /\
 (tollL (PL k 4)<=rowPrice (profile k 0) (amount k 0) (fourthAge k))%Z /\
 wideMarker (profile k 0) (amount k 0) (fourthAge k)+2<=fourthAge k/2 /\
 0<wideMarker (profile k 0) (amount k 0) (thirdLength (horizonY k)-1).
Proof.
 destruct parts as (_ & P3 & P & B & _). pose proof (cutT_low _ _ _ _ _ P) as Lo. pose proof (odd_low _ _ _ _ _ P3) as Lo3.
 pose proof (proj1 row3) as V3.
 destruct (cut_facts k 2 (Z.to_nat U4) (thirdLength (horizonY k)) U4 ((U3-9)/4)%Z X K EX ltac:(lia) (length_at _ _ V3 ltac:(lia)) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (fourth_cut k h K ltac:(rewrite <-Eh;exact J) S0 H1) as (Eu & Pd). rewrite <-Eh in Eu,Pd. rewrite <-Eu in Pd.
 assert (V4:Z.of_nat (fourthAge k)=U4) by (rewrite Eu;lia).
 pose proof (row_profile k 0 K ltac:(lia)) as R.
 destruct (cut_marks k 2 _ _ (fourthAge k) _ h K R ltac:(congruence) H2 H3 Zr ltac:(rewrite Eu;exact N) ltac:(rewrite Eu;exact J)) as (Ma & Mb).
 split;[exact V4|]. split;[rewrite Eu;exact J|]. split;[rewrite Eu;exact N|]. split;[clear -B V4;unfold bigT in B;apply Z.leb_le in B;lia|]. split;[exact Pd|exact (conj Ma Mb)].
Qed.
Lemma above_facts i : childT k U4 us z=true -> i<z ->
 let d:=profile k (S i) in let r:=amount k (S i) in let m:=indexAge k i in let u:=limitAt d r m in
 9<=u /\ slotOf (List.nth i us 0%Z)=(u-9) mod 4 /\
 ((u<m /\ fronts U4 us (S i)=frontOf ((u-9) mod 4) /\ 2*(8*k+96+16*i)<=u /\ (tollL (PL k (5+i))<=rowPrice d r u)%Z /\
   wideMarker d r u+2<=u/2 /\ 0<wideMarker d r (m-1)) \/
  (u=m /\ fronts U4 us (S i)=(if isF1 (fronts U4 us i) then lin3w12_guards.backF1 ((u-9) mod 4) else frontOf ((u-9) mod 4)))).
Proof.
 intros Ct Hi d r m u.
 destruct (row_up i Hi (ages i Hi)) as (V & N & _).
 pose proof (ages i Hi) as EM. fold d r m u in V,N. fold m in EM.
 assert (Sl:slotOf (List.nth i us 0%Z)=(u-9) mod 4).
 { unfold slotOf. rewrite <-V. replace (Z.of_nat u-9)%Z with (Z.of_nat (u-9)) by lia.
   change 4%Z with (Z.of_nat 4). rewrite <-Nat2Z.inj_mod. apply Nat2Z.id. }
 split;[exact N|]. split;[exact Sl|].
 destruct parts as (_ & _ & _ & _ & A & Kb). specialize (A i Hi). unfold aboveT in A. cbv zeta in A.
 cbn [fronts]. cbv zeta. rewrite Sl.
 unfold childT in Ct. rewrite List.forallb_forall in Ct. specialize (Ct i ltac:(apply List.in_seq;lia)). cbv zeta in Ct.
 set (U:=List.nth i us 0%Z) in *. apply Bool.andb_true_iff in A. destruct A as (N9 & A). apply Z.leb_le in N9.
 destruct (U<?markZ U4 us i)%Z eqn:Cut.
 - left. apply Bool.andb_true_iff in A. destruct A as (P & B). cbn [negb andb orb] in *. apply Z.leb_le in Ct.
   destruct (cut_facts k (S (S (S i))) u m U (markZ U4 us i) X K EX V EM P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & _ & J).
   destruct (profile_cut k (S i) m h K ltac:(lia) ltac:(lia) ltac:(rewrite <-Eh;exact J) S0 H1) as (_ & Pd). rewrite <-Eh in Pd.
   pose proof (row_profile k (S i) K ltac:(lia)) as R.
   destruct (cut_marks k _ _ _ u m h K R Eh H2 H3 Zr N J) as (Ma & Mb).
   split;[exact J|]. split;[reflexivity|]. split;[lia|]. split;[exact Pd|exact (conj Ma Mb)].
 - right. apply Bool.andb_true_iff in A. destruct A as (Q & _). apply Z.eqb_eq in Q. split;[apply Nat2Z.inj;congruence|reflexivity].
Qed.
End Level.
End WidthS.
