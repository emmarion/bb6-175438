From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e38_lvl lin3e41_tow lin3e565_seed lin3e565_tail lin3e572_depth lin3e572_real lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e696_law lin3e756_wide lin3e765_back lin3e766_roll lin3e767_back lin3e767_law lin3e768_choose lin3e777_choice lin3e777_step lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3ex7_c_w11_tests lin3ex7_pow lin3f10_guard lin3f27_link lin3i04_ten lin3i42_link lin3i48_level lin3i48_shape lin3i49_final lin3v14_face lin3w03_size lin3w11_rows lin3w12_guards lin3w12_rowg.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e223_place lin3e659_bound lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e653_find lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e786_switch lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e565_tail lin3e565_seed.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e766_roll.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e83_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e696_law lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e786_switch lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3e768_choose lin3e785_join lin3e756_wide lin3e767_back lin3f27_link.
Import ListNotations.
From L3 Require Import lin3e584_row lin3e786_switch lin3e786_test lin3e777_choice lin3e777_step lin3e767_law.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link lin3e659_bound lin3e572_real lin3e768_choose lin3e765_back lin3e767_back lin3e653_site lin3e653_find lin3e653_start lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg limitAt fourthAge.
From L3 Require Import lin3i04_ten.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3w11_rows lin3ex7_c_w11_tests.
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
Local Opaque safeT zeroT highT.
Definition cutT k j (U M X:Z) : bool :=
 (safeT k j (U-1) X && highT k j U (U/2) X && highT k j U (U/2-2) X && zeroT k j (M-1) X && (9<=?U) && (U<?M))%Z.
Definition bigT k (U:Z) : bool := (2*(16*Z.of_nat k+80)<=?U)%Z.
Lemma cut_facts k j u m U M X : 7<=k -> pK k=X -> Z.of_nat u=U -> Z.of_nat m=M -> cutT k j U M X=true ->
 exists h, u=S h /\ safeN k j h /\ highN k j (S h) (S h/2) /\ highN k j (S h) (S h/2-2) /\ S h/2-2+2<=S h/2 /\ zeroN k j (m-1) /\ 9<=u /\ u<m.
Proof.
 intros K EX EU EM T. unfold cutT in T. repeat rewrite Bool.andb_true_iff in T. destruct T as (((((T1 & T2) & T3) & T4) & T5) & T6).
 apply Z.leb_le in T5. apply Z.ltb_lt in T6. destruct u as [|h];[exfalso;lia|]. exists h.
 assert (H4:4<=S h/2) by (apply Nat.div_le_lower_bound;lia).
 assert (Hu:S h/2<=S h) by (apply Nat.Div0.div_le_upper_bound;lia).
 assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 split;[reflexivity|]. split;[exact (safe_test k j h (U-1)%Z X K EX ltac:(lia) T1)|].
 split;[exact (high_test k j (S h) (S h/2) U (U/2)%Z X K EX EU E2 Hu T2)|].
 split;[exact (high_test k j (S h) (S h/2-2) U (U/2-2)%Z X K EX EU ltac:(rewrite <-E2;lia) ltac:(lia) T3)|].
 split;[lia|]. split;[exact (zero_test k j (m-1) (M-1)%Z X K EX ltac:(lia) T4)|]. lia.
Qed.
Lemma cut_marks k j d r u m h : 7<=k -> isRow k j d r -> u=S h -> highN k j (S h) (S h/2-2) -> S h/2-2+2<=S h/2 -> zeroN k j (m-1) -> 9<=u -> u<m ->
 wideMarker d r u+2<=u/2 /\ 0<wideMarker d r (m-1).
Proof.
 intros K R -> H B Zr N J. split;[exact (row_back k j d r (S h) _ K R B H)|]. exact (row_wide k j d r (m-1) K R ltac:(lia) Zr).
Qed.
Definition slotOf (U:Z) : nat := Z.to_nat ((U-9) mod 4).
Lemma slot_at u U : Z.of_nat u=U -> 9<=u -> slotOf U<=3 /\ u=thirdDate (thirdLength u)+slotOf U.
Proof.
 intros <- N. unfold slotOf,thirdDate,thirdLength.
 pose proof (Z.mod_pos_bound (Z.of_nat u-9) 4 ltac:(lia)) as B. pose proof (Z.div_mod (Z.of_nat u-9) 4 ltac:(lia)) as D.
 assert (E:Z.of_nat ((u-9)/4)=((Z.of_nat u-9)/4)%Z) by (rewrite Nat2Z.inj_div;f_equal;lia).
 revert B D E. generalize ((Z.of_nat u-9) mod 4)%Z,((Z.of_nat u-9)/4)%Z,((u-9)/4). intros a b c. lia.
Qed.
Lemma length_at u U : Z.of_nat u=U -> 9<=u -> Z.of_nat (thirdLength u)=((U-9)/4)%Z.
Proof. intros <- N. unfold thirdLength. rewrite Nat2Z.inj_div. f_equal. lia. Qed.
Definition markZ (U4:Z) (us:list Z) (i:nat) : Z := match i with O=>(U4-9)/4 | S p=>(List.nth p us 0-9)/4 end%Z.
Definition isF1 (f:lin3f27_link.front) : bool := match f with F1=>true | _=>false end.
Fixpoint fronts (U4:Z) (us:list Z) (i:nat) : lin3f27_link.front :=
 match i with O=>frontOf (slotOf U4) | S p=>
  let U:=List.nth p us 0%Z in
  if (negb (U<?markZ U4 us p)%Z && isF1 (fronts U4 us p))%bool then lin3w12_guards.backF1 (slotOf U) else frontOf (slotOf U) end.
Definition aboveT k (X U4:Z) us (i:nat) : bool :=
 let U:=List.nth i us 0%Z in let M:=markZ U4 us i in
 ((9<=?U) && if U<?M then cutT k (S (S (S i))) U M X && bigT k U
   else (U=?M) && safeT k (S (S (S i))) (U-1) X)%Z%bool.
Definition levelT k z (X F U2 U3 U4:Z) us : bool :=
 (cutT k 0 U2 (F+1) X && bigT k U2 && cutT k 1 U3 ((U2-9)/4) X && bigT k U3 && cutT k 2 U4 ((U3-9)/4) X && bigT k U4
  && List.forallb (aboveT k X U4 us) (List.seq 0 z) && (Z.of_nat k<=?lin3ex7_pow.wS))%Z%bool.
Section Level.
Variables (k z:nat) (X F U2 U3 U4:Z) (us:list Z).
Hypothesis K : 7<=k.
Hypothesis Kz : k=z+7.
Hypothesis EX : pK k=X.
Hypothesis EF : Z.of_nat (finalK k)=F.
Hypothesis T : levelT k z X F U2 U3 U4 us=true.
Lemma parts : cutT k 0 U2 (F+1)%Z X=true /\ bigT k U2=true /\ cutT k 1 U3 ((U2-9)/4)%Z X=true /\ bigT k U3=true /\
 cutT k 2 U4 ((U3-9)/4)%Z X=true /\ bigT k U4=true /\ (forall i,i<z -> aboveT k X U4 us i=true) /\ (Z.of_nat k<=1073741808)%Z.
Proof.
 pose proof T as H. unfold levelT in H. repeat rewrite Bool.andb_true_iff in H.
 destruct H as (((((((A & B) & C) & D) & E) & G) & I) & J). apply lin3ex7_pow.cap_le in J.
 repeat (split;[assumption|]). split;[|exact J]. intros i Hi. rewrite List.forallb_forall in I. apply I. apply List.in_seq. lia.
Qed.
Lemma cutT_low j U M : cutT k j U M X=true -> (9<=U)%Z.
Proof. unfold cutT. repeat rewrite Bool.andb_true_iff. intros (((((_ & _) & _) & _) & H) & _). apply Z.leb_le. exact H. Qed.
Lemma big_at u U : Z.of_nat u=U -> bigT k U=true -> 2*(16*k+80)<=u.
Proof. intros E B. unfold bigT in B. apply Z.leb_le in B. lia. Qed.
Lemma row2 : Z.of_nat (horizonX k)=U2 /\ lin3e786_switch.secondToll k=true /\ lin3e786_test.secondOK k=true /\
 forall fr,freeAt 10 (lin3i48_shape.secondRow k) (fr,3) (frontOf (slotOf U2),3).
Proof.
 destruct parts as (P & B & _). pose proof (cutT_low _ _ _ P) as Lo.
 destruct (cut_facts k 0 (Z.to_nat U2) (S (finalK k)) U2 (F+1)%Z X K EX ltac:(lia) ltac:(lia) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (second_cut k h K S0 H1) as (Eu & _ & Tl & Ok). rewrite <-Eh in Eu.
 assert (V2:Z.of_nat (horizonX k)=U2) by (rewrite Eu;lia).
 split;[exact V2|]. split;[exact Tl|]. split;[exact Ok|]. intro fr.
 pose proof (row_second k K) as R. pose proof (row_paid k 0 _ _ (S h) K R H1) as Pd. rewrite <-Eh,<-Eu in Pd.
 destruct (cut_marks k 0 _ _ (horizonX k) (S (finalK k)) h K R ltac:(congruence) H2 H3 Zr ltac:(rewrite Eu;exact N) ltac:(rewrite Eu;exact J)) as (Ma & Mb).
 destruct (slot_at _ _ V2 ltac:(rewrite Eu;exact N)) as (Sl & Es).
 exact (lin3w12_rowg.cut_two k 10 fr _ _ K ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Sl Es ltac:(rewrite Eu;exact J)
   ltac:(pose proof (big_at _ _ V2 B);lia) Pd Ma Mb).
Qed.
Lemma row3 : Z.of_nat (horizonY k)=U3 /\ lin3e768_choose.extra k=false /\ lin3i48_shape.rowOK (lin3i48_shape.thirdRow k) /\
 forall fr,freeAt 11 (lin3i48_shape.thirdRow k) (fr,3) (frontOf (slotOf U3),3).
Proof.
 destruct parts as (P2 & _ & P & B & _). pose proof (cutT_low _ _ _ P) as Lo. pose proof (cutT_low _ _ _ P2) as Lo2. destruct row2 as (V2 & _).
 destruct (cut_facts k 1 (Z.to_nat U3) (thirdLength (horizonX k)) U3 ((U2-9)/4)%Z X K EX ltac:(lia) (length_at _ _ V2 ltac:(lia)) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (third_cut k h K ltac:(rewrite <-Eh;exact J) S0 H1) as (Eu & Ex & Pd). rewrite <-Eh in Eu.
 assert (V3:Z.of_nat (horizonY k)=U3) by (rewrite Eu;lia).
 split;[exact V3|]. split;[exact Ex|]. split.
 { unfold lin3i48_shape.thirdRow,lin3i48_shape.rowOK,lin3i48_shape.cutOK. cbv zeta. right.
   rewrite (lin3i49_final.third_base k K). change (dP (lin3e572_depth.desc (lin3e572_real.thirdData k 0))) with (PL k 3). exact Pd. }
 intro fr. unfold lin3i48_shape.thirdRow. cbv zeta. rewrite (lin3i49_final.third_base k K).
 pose proof (row_third k K) as R.
 destruct (cut_marks k 1 _ _ (horizonY k) _ h K R ltac:(congruence) H2 H3 Zr ltac:(rewrite Eu;exact N) ltac:(rewrite Eu;exact J)) as (Ma & Mb).
 destruct (slot_at _ _ V3 ltac:(rewrite Eu;exact N)) as (Sl & Es).
 exact (lin3w12_rowg.cut_three k 11 fr _ _ K ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) Sl Es ltac:(rewrite Eu;exact J)
   ltac:(pose proof (big_at _ _ V3 B);lia) Pd Ma Mb).
Qed.
Lemma row4 : Z.of_nat (fourthAge k)=U4 /\ lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) /\
 forall fr,freeAt 12 (lin3i48_shape.fourthRow k) (fr,3) (frontOf (slotOf U4),3).
Proof.
 destruct parts as (_ & _ & P3 & _ & P & B & _). pose proof (cutT_low _ _ _ P) as Lo. pose proof (cutT_low _ _ _ P3) as Lo3. destruct row3 as (V3 & _).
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
   ltac:(pose proof (big_at _ _ V4 B);lia) Pd Ma Mb).
Qed.
Lemma row_up i : i<z -> Z.of_nat (indexAge k i)=markZ U4 us i ->
 Z.of_nat (limitAt (profile k (S i)) (amount k (S i)) (indexAge k i))=List.nth i us 0%Z /\ 9<=limitAt (profile k (S i)) (amount k (S i)) (indexAge k i) /\
 lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i) /\ freeAt (13+Z.of_nat i)%Z (lin3i48_shape.aboveRow k i) (fronts U4 us i,3) (fronts U4 us (S i),3).
Proof.
 intros Hi EM. destruct parts as (_ & _ & _ & _ & _ & _ & A & Kb). specialize (A i Hi). unfold aboveT in A. cbv zeta in A.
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
     ltac:(pose proof (big_at _ _ VU B);lia) Pd Ma Mb).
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
Lemma ages i : i<z -> Z.of_nat (indexAge k i)=markZ U4 us i.
Proof.
 induction i as [|i IH];intro Hi.
 - destruct row4 as (V4 & _). destruct parts as (_ & _ & _ & _ & P & _). pose proof (cutT_low _ _ _ P).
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
 split;[split;[exact (above_tests z (le_n _))|exact Logic.I]|]. intro E. destruct row3 as (_ & E3 & _). rewrite E3 in E. discriminate E.
Qed.
Theorem level_rows fr : lin3w03_size.rowsAll2 10 (Pnx (upperP k)) (fr,3) (lin3i48_shape.rowsOf k z)
 ((frontOf (slotOf U2),3)::(frontOf (slotOf U3),3)::(fronts U4 us 0,3)::lin3w12_guards.aboveF (fun i=>(fronts U4 us i,3)) z).
Proof.
 destruct row2 as (_ & _ & _ & A). destruct row3 as (_ & _ & _ & B). destruct row4 as (_ & _ & C).
 exact (lin3w12_guards.rows_all2 k z _ _ (fun i=>(fronts U4 us i,3)) (fr,3) K (A _) (B _) (C _) (fun i Hi=>proj2 (proj2 (above_at i Hi)))).
Qed.
End Level.
Theorem shape_of n z X F U2 U3 U4 us : 7<=level n -> level n=z+7 -> pK (level n)=X -> Z.of_nat (finalK (level n))=F ->
 levelT (level n) z X F U2 U3 U4 us=true -> lin3v14_face.shapeF n z.
Proof.
 intros K Kz EX EF T. unfold lin3v14_face.shapeF. cbv zeta.
 destruct (row3 _ z X F U2 U3 U4 us K Kz EX EF T) as (_ & E & O3 & _). destruct (row4 _ z X F U2 U3 U4 us K Kz EX EF T) as (_ & O4 & _).
 split;[exact E|]. split;[exact O3|]. split;[exact O4|]. intros i Hi. exact (proj1 (proj2 (above_at _ z X F U2 U3 U4 us K Kz EX EF T i Hi))).
Qed.
Theorem entry_of n z X F U2 U3 U4 us : 7<=level n -> level n=z+7 -> pK (level n)=X -> Z.of_nat (finalK (level n))=F ->
 levelT (level n) z X F U2 U3 U4 us=true -> lin3e696_law.rootCase (level n) (lin3e671_law.rootDate (level n)) -> lin3i48_level.entryW n z.
Proof.
 intros K Kz EX EF T Rc. unfold lin3i48_level.entryW. cbv zeta.
 split;[exact (level_entry _ z X F U2 U3 U4 us K Kz EX EF T)|]. split;[|exact Rc].
 exact (proj1 (proj2 (proj2 (row2 _ z X F U2 U3 U4 us K Kz EX EF T)))).
Qed.
End WidthS.
