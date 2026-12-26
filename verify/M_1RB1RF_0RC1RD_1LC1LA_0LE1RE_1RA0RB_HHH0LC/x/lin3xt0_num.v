(* lin3xt0_num (stage lin3xt0): THE TALL ROW FROM INTEGER TESTS, any row index.
   tallE = safe one date earlier, TOLL PAID at the half marker (32771/3072 = 10.6676 tops), marker 0 under AP one date before the deadline.  No test at any marker below the half one.
   A row is (date, kind); kind Old kd = the rows of lin3xe2_num, kind Tall = this law.  Row two: tall_two (lin3w35_second), row three: tall_three, row 4+i with i a variable: tall_up. *)
From L3 Require lin3e227_upper lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e765_back lin3e768_choose lin3e671_law lin3e668_law lin3e786_switch lin3e786_test lin3f27_fold lin3f27_link lin3f34_rows lin3i04_rows lin3i23_rows lin3i42_link lin3i48_shape lin3i49_final lin3i49_rows lin3w01_ties lin3w03_size lin3w11_rows lin3w12_guards lin3w12_rowg lin3w36_third lin3w54_third lin3w54_spent lin3w54_wlevel lin3w54_wfast lin3xd7_root lin3v18_second lin3v18_facew lin3e566_law lin3e41_fin lin3e565_tail lin3e586_gain lin3w48_c_w36_test lin3w48_c_w18_low lin3w48_c_w12_level lin3w48_c_w11_tests lin3xe2_row lin3xe2_rows lin3e83_law lin3xe2_test lin3xe2_num lin3xt0_tall lin3w48_c_w24_two lin3w24_tight lin3w35_second lin3e729_ready lin3e729_row lin3f57_third lin3f58_third lin3f59_rows lin3e648_initial lin3e763_facts lin3e668_law lin3e735_plain lin3e695_line lin3f61_toll lin3v18_second.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
From L3 Require Import lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3xe2_rows.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation rkind := lin3xe2_num.rkind.
Local Notation linkAt := lin3xt0_tall.linkAt.
Local Notation linksAt := lin3xt0_tall.linksAt.
Local Notation tollN := lin3w48_c_w24_two.tollN.
Definition tallE (e:ent) (U M X:Z) : bool := safeE e (U-1) X &&& tollE e U (U/2) X &&& zeroE e (M-1) X &&& (9<=?U)%Z &&& (U<?M)%Z.
Definition tallT k (e:ent) (U M X:Z) : bool := bigT k U &&& tallE e U M X.
Lemma tall_facts k j u m U M X : 7<=k -> pK k=X -> Z.of_nat u=U -> Z.of_nat m=M -> tallE (direct k X j) U M X=true ->
 exists h,u=S h /\ safeN k j h /\ tollN k j (S h) (S h/2) /\ zeroN k j (m-1) /\ 9<=u /\ u<m.
Proof.
 intros K EX EU EM T. unfold tallE in T. rewrite safe_e,toll_e,zero_e in T. repeat rewrite lz in T. repeat rewrite Bool.andb_true_iff in T.
 destruct T as ((((T1 & T2) & T3) & T4) & T5). apply Z.leb_le in T4. apply Z.ltb_lt in T5. destruct u as [|h];[exfalso;lia|]. exists h.
 assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 split;[reflexivity|]. split;[exact (safe_test k j h (U-1)%Z X K EX ltac:(lia) T1)|].
 split;[exact (lin3w48_c_w24_two.toll_test k j (S h) (S h/2) U (U/2)%Z X K EX EU E2 (half_le _) T2)|].
 split;[exact (zero_test k j (m-1) (M-1)%Z X K EX ltac:(lia) T3)|]. lia.
Qed.
Lemma tall_low e U M X : tallE e U M X=true -> (9<=U<M)%Z.
Proof. unfold tallE. repeat rewrite lz. repeat rewrite Bool.andb_true_iff. intros ((_ & A) & B). apply Z.leb_le in A. apply Z.ltb_lt in B. exact (conj A B). Qed.
(* ROW THREE *)
Theorem third_date k h : 7<=k -> S h<thirdLength (horizonX k) -> safeN k 1 h -> (tollL (PL k 3)<=rowPrice (d4K k 0 0 0) (thirdValue k 0) (S h))%Z ->
 horizonY k=S h /\ lin3e768_choose.extra k=false.
Proof.
 intros K M A T. destruct (computed_third k K) as (_ & L & Q).
 assert (Lo:h<horizonY k) by (apply (proj1 (Q h ltac:(lia)));exact (third_safe k h K A)).
 assert (Up:~S h<horizonY k).
 { intro J. pose proof (lin3e653_find.limit_spec (d4K k 0 0 0) (thirdValue k 0) (thirdLength (horizonX k))) as (_ & _ & Pr).
   change (limitAt (d4K k 0 0 0) (thirdValue k 0) (thirdLength (horizonX k))) with (horizonY k) in Pr. specialize (Pr (S h) J).
   destruct (lin3f57_third.third_rapid k ltac:(lia)) as (_ & _ & _ & R1 & R2 & _). change (dP (d4K k 0 0 0)) with (PL k 3) in R1,R2. lia. }
 assert (E:horizonY k=S h) by lia. split;[exact E|]. apply lin3f61_toll.extra_off. rewrite E. exact T.
Qed.
Lemma third_basic k : 7<=k -> lin3f59_rows.basicRow (d4K k 0 0 0,thirdValue k 0,horizonY k,thirdLength (horizonX k),lin3e729_caller.returnFields (d4K k 0 0 0) (thirdValue k 0) (horizonY k)).
Proof.
 intro K. split;[reflexivity|]. split;[exact (lin3e42_fast.regA_PL k 3 ltac:(lia))|]. split;[exact (lin3e735_plain.plain_third k K)|]. split;[exact (lin3f58_third.third_money k)|].
 split;[exact (lin3e695_line.third_lined k K)|]. intros i I. exact (lin3f58_third.third_funded k i K I).
Qed.
Theorem tall_three k X U M : 7<=k -> pK k=X -> Z.of_nat (thirdLength (horizonX k))=M -> tallT k (direct k X 1) U M X=true ->
 okThird k /\ Z.of_nat (horizonY k)=U /\ 9<=horizonY k /\ forall fr,linkAt 11 (row3 k) (fr,3) (frontOf (slotOf U),3).
Proof.
 intros K EX EM T. unfold tallT in T. apply lin3xe2_num.both in T. destruct T as (B & T). pose proof (tall_low _ _ _ _ T) as Lo.
 destruct (tall_facts k 1 (Z.to_nat U) _ U M X K EX ltac:(lia) EM T) as (h & Eh & S0 & H1 & Zr & N & J).
 pose proof (row_third k K) as R. pose proof (lin3w48_c_w24_two.row_toll k 1 _ _ (S h) (S h/2) K R (half_le _) H1) as Pd.
 change (tollL (dP (d4K k 0 0 0))<=rowPrice (d4K k 0 0 0) (thirdValue k 0) (S h))%Z in Pd. change (dP (d4K k 0 0 0)) with (PL k 3) in Pd.
 destruct (third_date k h K ltac:(rewrite <-Eh;exact J) S0 Pd) as (Eu & Ex). rewrite <-Eh in Eu,Pd.
 assert (V3:Z.of_nat (horizonY k)=U) by (rewrite Eu;lia).
 assert (Nl:isLow (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k))=false) by (apply low_paid;rewrite Eu;exact Pd).
 split;[right;split;[exact Ex|unfold okRow;rewrite Nl;discriminate]|]. split;[exact V3|]. split;[rewrite Eu;exact N|].
 intro fr. unfold row3,rowX. rewrite Ex,Nl. destruct (slot_at _ _ V3 ltac:(rewrite Eu;exact N)) as (Sl & Es).
 destruct (lin3e729_ready.ready_third k _ _ K (computed_second k K) (computed_third k K) ltac:(rewrite Eu;exact J)) as (_ & _ & _ & _ & _ & Mk).
 destruct R as (_ & El & Ek & Ep & _).
 apply (lin3xt0_tall.tall_link k 2 11 _ _ (horizonY k) _ fr (thirdLength (horizonY k)) _ K);
  [lia|exact El|exact Ek|exact Ep|exact (third_basic k K)|exact (lin3f57_third.third_rapid k ltac:(lia))|exact Mk|pose proof (lin3xe2_num.big_up _ _ _ V3 B);lia
  |rewrite Eu;exact J|rewrite Eu;exact Pd|exact (row_zero k 1 _ _ _ K (row_third k K) Zr)|exact Sl|exact Es|unfold rOK;lia|unfold rOK;lia].
Qed.
(* ROW 4+i *)
Theorem tall_up k X i U M : 7<=k -> i+6<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X -> Z.of_nat (md k i)=M -> tallT k (direct k X (S (S i))) U M X=true ->
 okRow (profile k i) (amount k i) (ud k i) (md k i) (3+i) /\ Z.of_nat (ud k i)=U /\ 9<=ud k i /\
 forall fr,linkAt (12+Z.of_nat i)%Z (rowP k i) (fr,3) (frontOf (slotOf U),3).
Proof.
 intros K I Kb EX EM T. unfold tallT in T. apply lin3xe2_num.both in T. destruct T as (B & T). pose proof (tall_low _ _ _ _ T) as Lo.
 destruct (tall_facts k (S (S i)) (Z.to_nat U) _ U M X K EX ltac:(lia) EM T) as (h & Eh & S0 & H1 & Zr & N & J).
 pose proof (row_profile k i K I) as R. pose proof (proj1 (proj2 (proj2 (proj2 R)))) as EP.
 pose proof (lin3w48_c_w24_two.row_toll k (S (S i)) _ _ (S h) (S h/2) K R (half_le _) H1) as Pd.
 change (tollL (dP (profile k i))<=rowPrice (profile k i) (amount k i) (S h))%Z in Pd.
 assert (Eu:ud k i=S h).
 { rewrite EP in Pd. destruct i as [|i].
   - exact (lin3i04_rows.fourth_squeeze k (k-7) h ltac:(lia) ltac:(rewrite <-Eh;exact J) (profile_safe k 0 h K ltac:(lia) S0) Pd).
   - exact (lin3i23_rows.row_squeeze k (S i) (k-6-S i) (md k (S i)) h ltac:(lia) ltac:(lia) ltac:(rewrite <-Eh;exact J) (profile_safe k (S i) h K I S0) Pd). }
 rewrite <-Eh in Eu,Pd. assert (VU:Z.of_nat (ud k i)=U) by (rewrite Eu;lia).
 assert (Nl:isLow (profile k i) (amount k i) (ud k i) (md k i)=false) by (apply low_paid;rewrite Eu;exact Pd).
 split;[unfold okRow;rewrite Nl;discriminate|]. split;[exact VU|]. split;[rewrite Eu;exact N|].
 intro fr. unfold rowP,rowX. rewrite Nl. destruct (slot_at _ _ VU ltac:(rewrite Eu;exact N)) as (Sl & Es).
 assert (Rd:lin3e729_row.readyRow (profile k i) (amount k i) (3+i) (ud k i) (md k i)).
 { destruct i as [|i].
   - exact (lin3e729_ready.ready_higher k 0 _ (S (k-7)) _ _ K ltac:(lia) (lin3e648_initial.fourth_facts k (k-7) ltac:(lia)) (fun _=>eq_refl)).
   - exact (lin3e729_ready.ready_higher k (S i) _ (k-S i-6) _ _ K ltac:(lia) (lin3e763_facts.generated_facts k (S i) (k-S i-6) ltac:(lia) ltac:(lia)) (fun H=>ltac:(discriminate H))). }
 destruct (Rd ltac:(rewrite Eu;exact J)) as (_ & _ & Ra & _ & _ & Mk). pose proof R as (_ & El & Ek & _ & _).
 apply (lin3xt0_tall.tall_link k (3+i) (12+Z.of_nat i)%Z _ _ (ud k i) _ fr (thirdLength (ud k i)) _ K);
  [lia|exact El|exact Ek|exact EP|exact (lin3f59_rows.profile_basic k i (md k i) K I)|exact Ra|exact Mk|pose proof (lin3xe2_num.big_up _ _ _ VU B);lia
  |rewrite Eu;exact J|rewrite Eu;exact Pd|exact (row_zero k (S (S i)) _ _ _ K R Zr)|exact Sl|exact Es|unfold rOK;lia|unfold rOK;lia].
Qed.
(* ROW TWO (lin3w35_second.second_tight as a link) *)
Theorem tall_two k X F U2 mg : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> lin3w48_c_w24_two.paidT k X F U2=true -> bigT k U2=true -> rOK mg -> rOK (mg+1) ->
 Z.of_nat (horizonX k)=U2 /\ lin3e786_switch.secondToll k=true /\ lin3e786_test.secondOK k=true /\ 9<=horizonX k /\
 forall fr,linkAt mg (lin3i48_shape.secondRow k) (fr,3) (frontOf (slotOf U2),3).
Proof.
 intros K EX EF T B R0 R1. destruct (lin3w48_c_w24_two.paid_facts k X F U2 K EX EF T) as (V2 & Tl & Ok & J & E).
 pose proof (lin3xe2_num.big_up _ _ _ V2 B) as Bg. split;[exact V2|]. split;[exact Tl|]. split;[exact Ok|]. split;[lia|]. intro fr.
 destruct (slot_at _ _ V2 ltac:(lia)) as (Sl & Es).
 destruct (lin3w35_second.second_tight k mg fr _ _ K R0 R1 ltac:(lia) ltac:(lia) Sl Es E) as (G & Fr).
 assert (J1:horizonX k<S (finalK k)) by lia. exact (lin3xt0_tall.guard_link mg _ _ _ _ _ _ _ J1 Fr G).
Qed.
