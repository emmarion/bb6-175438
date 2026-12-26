From L3 Require lin3e11_dom lin3e227_upper lin3e38_lvl lin3e41_fin lin3e41_tow lin3e437_six lin3e554_source lin3e565_tail lin3e566_law lin3e570_row lin3e573_order lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e765_back lin3e83_law lin3e9_unit lin3ex7_c_w12_level lin3ex7_pow lin3f27_link lin3i42_link lin3w11_rows lin3w12_guards lin3w12_rowg.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound lin3e671_law.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e653_find lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
From L3 Require Import lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e437_six lin3e554_source lin3e653_start lin3e565_tail lin3e570_row.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e671_law lin3e83_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e659_bound lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3f27_link.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3f27_link.
Import ListNotations.
From L3 Require Import lin3e584_row.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3f27_link lin3e659_bound lin3e566_law lin3e41_fin lin3e765_back lin3e653_site lin3e653_find lin3e653_start lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg limitAt fourthAge.
From L3 Require Import lin3e566_law lin3w11_rows.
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
Local Opaque lin3ex7_c_w11_tests.safeT lin3ex7_c_w11_tests.zeroT lin3ex7_c_w11_tests.highT.
From L3 Require Import lin3ex7_c_w12_level.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Definition childT k (U4:Z) (us:list Z) (z:nat) : bool :=
 List.forallb (fun i=>let U:=List.nth i us 0%Z in (negb (U<?markZ U4 us i) || (2*(8*Z.of_nat k+96+16*Z.of_nat i)<=?U))%Z%bool) (List.seq 0 z).
Section Facts.
Variables (k z:nat) (X F U2 U3 U4:Z) (us:list Z).
Hypothesis K : 7<=k.
Hypothesis Kz : k=z+7.
Hypothesis EX : pK k=X.
Hypothesis EF : Z.of_nat (finalK k)=F.
Hypothesis T : levelT k z X F U2 U3 U4 us=true.
Lemma second_facts : 9<=horizonX k /\ horizonX k<=finalK k /\
 (tollL (dP (secondD k))<=valueAt (secondD k) (initialUpper k) (horizonX k) (horizonX k/2-2))%Z /\
 (valueAt (secondD k) (initialUpper k) (finalK k) 0<=AP (dP (secondD k)))%Z /\
 0<wideMarker (secondD k) (initialUpper k) (finalK k).
Proof.
 destruct (parts k z X F U2 U3 U4 us K Kz T) as (P & B & _). pose proof (cutT_low _ _ _ _ _ P) as Lo.
 destruct (cut_facts k 0 (Z.to_nat U2) (S (finalK k)) U2 (F+1)%Z X K EX ltac:(lia) ltac:(lia) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (second_cut k h K S0 H1) as (Eu & _). rewrite Eu.
 pose proof (row_second k K) as R.
 pose proof (half_le (S h)) as Hf.
 assert (Ef:S (finalK k)-1=finalK k) by lia. rewrite Ef in Zr.
 split;[lia|]. split;[lia|].
 split;[exact (row_high k 0 _ _ (S h) (S h/2-2) K R ltac:(lia) H2)|].
 split;[exact (row_zero k 0 _ _ (finalK k) K R Zr)|exact (row_wide k 0 _ _ (finalK k) K R ltac:(lia) Zr)].
Qed.
Lemma third_facts : Z.of_nat (horizonY k)=U3 /\ horizonY k<thirdLength (horizonX k) /\ 9<=horizonY k /\ 2*(16*k+80)<=horizonY k /\
 (tollL (PL k 3)<=rowPrice (d4K k 0 0 0) (thirdValue k 0) (horizonY k))%Z /\
 wideMarker (d4K k 0 0 0) (thirdValue k 0) (horizonY k)+2<=horizonY k/2 /\
 0<wideMarker (d4K k 0 0 0) (thirdValue k 0) (thirdLength (horizonX k)-1).
Proof.
 destruct (parts k z X F U2 U3 U4 us K Kz T) as (P2 & _ & P & B & _). pose proof (cutT_low _ _ _ _ _ P) as Lo. pose proof (cutT_low _ _ _ _ _ P2) as Lo2.
 pose proof (proj1 (row2 k z X F U2 U3 U4 us K Kz EX EF T)) as V2.
 destruct (cut_facts k 1 (Z.to_nat U3) (thirdLength (horizonX k)) U3 ((U2-9)/4)%Z X K EX ltac:(lia) (length_at _ _ V2 ltac:(lia)) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (third_cut k h K ltac:(rewrite <-Eh;exact J) S0 H1) as (Eu & Ex & Pd). rewrite <-Eh in Eu.
 assert (V3:Z.of_nat (horizonY k)=U3) by (rewrite Eu;lia).
 pose proof (row_third k K) as R.
 destruct (cut_marks k 1 _ _ (horizonY k) _ h K R ltac:(congruence) H2 H3 Zr ltac:(rewrite Eu;exact N) ltac:(rewrite Eu;exact J)) as (Ma & Mb).
 split;[exact V3|]. split;[rewrite Eu;exact J|]. split;[rewrite Eu;exact N|]. split;[clear -B V3;unfold bigT in B;apply Z.leb_le in B;lia|]. split;[exact Pd|exact (conj Ma Mb)].
Qed.
Lemma fourth_facts : Z.of_nat (fourthAge k)=U4 /\ fourthAge k<thirdLength (horizonY k) /\ 9<=fourthAge k /\ 2*(16*k+80)<=fourthAge k /\
 (tollL (PL k 4)<=rowPrice (profile k 0) (amount k 0) (fourthAge k))%Z /\
 wideMarker (profile k 0) (amount k 0) (fourthAge k)+2<=fourthAge k/2 /\
 0<wideMarker (profile k 0) (amount k 0) (thirdLength (horizonY k)-1).
Proof.
 destruct (parts k z X F U2 U3 U4 us K Kz T) as (_ & _ & P3 & _ & P & B & _). pose proof (cutT_low _ _ _ _ _ P) as Lo. pose proof (cutT_low _ _ _ _ _ P3) as Lo3.
 pose proof (proj1 third_facts) as V3.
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
 destruct (row_up k z X F U2 U3 U4 us K Kz EX T i Hi (ages k z X F U2 U3 U4 us K Kz EX EF T i Hi)) as (V & N & _).
 pose proof (ages k z X F U2 U3 U4 us K Kz EX EF T i Hi) as EM. fold d r m u in V,N. fold m in EM.
 assert (Sl:slotOf (List.nth i us 0%Z)=(u-9) mod 4).
 { unfold slotOf. rewrite <-V. replace (Z.of_nat u-9)%Z with (Z.of_nat (u-9)) by lia.
   change 4%Z with (Z.of_nat 4). rewrite <-Nat2Z.inj_mod. apply Nat2Z.id. }
 split;[exact N|]. split;[exact Sl|].
 destruct (parts k z X F U2 U3 U4 us K Kz T) as (_ & _ & _ & _ & _ & _ & A & Kb). specialize (A i Hi). unfold aboveT in A. cbv zeta in A.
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
End Facts.
End WidthS.
