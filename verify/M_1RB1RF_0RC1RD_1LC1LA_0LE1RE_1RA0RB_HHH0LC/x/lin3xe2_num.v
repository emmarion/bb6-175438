From L3 Require lin3e227_upper lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e765_back lin3e768_choose lin3e671_law lin3e668_law lin3e786_switch lin3e786_test lin3f27_fold lin3f27_link lin3f34_rows lin3i04_rows lin3i23_rows lin3i42_link lin3i48_shape lin3i49_final lin3i49_rows lin3w01_ties lin3w03_size lin3w11_rows lin3w12_guards lin3w12_rowg lin3w36_third lin3w54_third lin3w54_spent lin3w54_wlevel lin3w54_wfast lin3xd7_root lin3v18_second lin3v18_facew lin3e566_law lin3e41_fin lin3e565_tail lin3e586_gain lin3w48_c_w36_test lin3w48_c_w18_low lin3w48_c_w12_level lin3w48_c_w11_tests lin3xe2_row lin3xe2_rows lin3e83_law lin3xe2_test.
From Coq Require Import Arith List ZArith NArith Lia Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
From L3 Require Import lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3xe2_rows.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
(* lin3xe2_num: the rows decided by integer tests, by induction over the list of rows.
   A row is given as (date, kind); kind Norm = price paid at the date or date equal to the deadline, OddU = unpaid at an odd date, EvenU = row three unpaid at a date 2 mod 4. *)
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation rowsAll2 := lin3w03_size.rowsAll2.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation oddRowT := lin3w48_c_w36_test.oddRowT.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation thirdDate := lin3e565_seed.thirdDate.
Inductive rkind := Norm | OddU | EvenU.
Definition oddFront (U:Z) : lin3f27_link.front := if (U mod 4=?1)%Z then FV else F1.
Definition nextF (f:lin3f27_link.front) (U M:Z) (kd:rkind) : lin3f27_link.front := match kd with
 | OddU => oddFront U | EvenU => F1
 | Norm => if (negb (U<?M)%Z && isF1 f)%bool then lin3w12_guards.backF1 (slotOf U) else frontOf (slotOf U) end.
Definition rowT k X (i:nat) (U M:Z) (kd:rkind) (e:ent) : bool := match kd with
 | Norm => (9<=?U)%Z &&& (if (U<?M)%Z then bigT k U &&& cutE e U M X else (1<=?i) &&& (U=?M)%Z &&& safeE e (U-1) X)
 | OddU => lin3xe2_test.oddRowS k e U M X | EvenU => false end.
Fixpoint upT k X (tb:nat->ent) (i:nat) (M:Z) (us:list (Z*rkind)) : bool := match us with
 | nil => true | (U,kd)::us' => rowT k X i U M kd (tb (S (S i))) &&& upT k X tb (S i) ((U-9)/4) us' end.
Fixpoint upF (f:lin3f27_link.front) (M:Z) (us:list (Z*rkind)) : list lin3f27_link.front := match us with
 | nil => nil | (U,kd)::us' => let g:=nextF f U M kd in g::upF g ((U-9)/4) us' end.
Definition thirdT k X (U M:Z) (kd:rkind) (e:ent) : bool := match kd with
 | Norm => bigT k U &&& cutE e U M X | OddU => lin3xe2_test.oddRowS k e U M X | EvenU => lin3w54_wfast.evenRowE k e U M X end.
Lemma both (a b:bool) : a &&& b=true -> a=true /\ b=true. Proof. destruct a;[auto|discriminate]. Qed.
Lemma odd_front u U : Z.of_nat u=U -> lin3xe2_row.lowFront u=oddFront U.
Proof.
 intros <-. unfold lin3xe2_row.lowFront,oddFront. change 4%Z with (Z.of_nat 4). rewrite <-Nat2Z.inj_mod.
 destruct (Nat.eqb_spec (u mod 4) 1) as [E|E];[rewrite E;reflexivity|]. rewrite (proj2 (Z.eqb_neq _ _)) by lia. reflexivity.
Qed.
Lemma cut_low k j U M X : cutT k j U M X=true -> (9<=U)%Z.
Proof. unfold cutT. repeat rewrite Bool.andb_true_iff. intros (((((_ & _) & _) & _) & H) & _). apply Z.leb_le. exact H. Qed.
Local Opaque cutT.
Lemma big_up u U k : Z.of_nat u=U -> bigT k U=true -> 2*(16*k+80)<=u.
Proof. intros E B. unfold bigT in B. apply Z.leb_le in B. lia. Qed.
Lemma limit_low k i m h : 7<=k -> i+6<=k -> S h<m -> (forall u,u<=h -> (rowPrice (profile k i) (amount k i) u<=dM (profile k i))%Z) ->
 (4^Z.of_nat (dP (profile k i))<=4*rowPrice (profile k i) (amount k i) (S h))%Z -> limitAt (profile k i) (amount k i) m=S h.
Proof.
 intros K I J Safe Ov. apply lin3e653_find.limit_eq. split;[lia|]. split;[right|intros a A;apply Safe;lia].
 assert (Md:dM (profile k i)=lin3e586_gain.ceiling (dP (profile k i))) by reflexivity. rewrite Md. unfold lin3e586_gain.ceiling.
 revert Ov. generalize (rowPrice (profile k i) (amount k i) (S h)) (dP (profile k i)). intros p P Ov.
 pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)) as Dv. revert Ov Dv.
 generalize ((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z (4^Z.of_nat P)%Z. clear. intros. lia.
Qed.
(* One row, any index i above row three. *)
Theorem up_row k X i U M kd : 7<=k -> i+6<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X -> Z.of_nat (md k i)=M -> rowT k X i U M kd (direct k X (S (S i)))=true ->
 okRow (profile k i) (amount k i) (ud k i) (md k i) (3+i) /\ Z.of_nat (ud k i)=U /\ 9<=ud k i /\
 forall fr,freeAt (12+Z.of_nat i)%Z (rowP k i) (fr,3) (nextF fr U M kd,3).
Proof.
 intros K I Kb EX EM T.
 assert (R0:rOK (12+Z.of_nat i)) by (unfold rOK;lia). assert (R1:rOK (12+Z.of_nat i+1)) by (unfold rOK;lia).
 pose proof (row_profile k i K I) as R. pose proof (proj1 (proj2 (proj2 (proj2 R)))) as EP.
 destruct kd;cbn [rowT] in T;[| |discriminate T].
 - apply both in T. destruct T as (N9 & T). apply Z.leb_le in N9. destruct (U<?M)%Z eqn:Cut.
   + apply both in T. destruct T as (B & P). rewrite cut_e in P.
     destruct (cut_facts k (S (S i)) (Z.to_nat U) (md k i) U M X K EX ltac:(lia) EM P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
     assert (VU:Z.of_nat (Z.to_nat U)=U) by lia. pose proof (big_up _ _ _ VU B) as Bg.
     assert (Q:ud k i=S h /\ (tollL (PL k (4+i))<=rowPrice (profile k i) (amount k i) (S h))%Z).
     { destruct i as [|i].
       - exact (fourth_cut k h K ltac:(rewrite <-Eh;exact J) S0 H1).
       - exact (profile_cut k (S i) (md k (S i)) h K ltac:(lia) ltac:(lia) ltac:(rewrite <-Eh;exact J) S0 H1). }
     destruct Q as (Eu & Pd). rewrite <-Eh in Eu,Pd. change (4+i) with (S (S (S (S i)))) in Pd. rewrite <-EP in Pd.
     assert (Nl:isLow (profile k i) (amount k i) (ud k i) (md k i)=false) by (apply low_paid;rewrite Eu;exact Pd).
     split;[unfold okRow;rewrite Nl;discriminate|]. split;[rewrite Eu;exact VU|]. split;[rewrite Eu;exact N|].
     intro fr. cbn [nextF]. rewrite Cut. cbn [negb andb]. unfold rowP,rowX. rewrite Nl.
     destruct (cut_marks k _ _ _ (Z.to_nat U) _ h K R Eh H2 H3 Zr N J) as (Ma & Mb). destruct (slot_at _ _ VU N) as (Sl & Es).
     destruct i as [|i].
     * pose proof (lin3w12_rowg.cut_four k (k-7) (12+Z.of_nat 0)%Z fr (thirdLength (Z.to_nat U)) (slotOf U)) as G. cbv zeta in G.
       change (lin3e653_site.fourthAge k) with (ud k 0) in G. change (thirdLength (horizonY k)) with (md k 0) in G. rewrite Eu in G. rewrite Eu.
       exact (G ltac:(lia) R0 R1 Sl Es J ltac:(lia) ltac:(rewrite <-EP;exact Pd) Ma Mb).
     * pose proof (lin3w12_rowg.cut_prof k (S i) (k-(S i+6)) (md k (S i)) (12+Z.of_nat (S i))%Z fr (thirdLength (Z.to_nat U)) (slotOf U)) as G. cbv zeta in G.
       change (limitAt (profile k (S i)) (amount k (S i)) (md k (S i))) with (ud k (S i)) in G. rewrite Eu in G. rewrite Eu.
       exact (G ltac:(lia) ltac:(lia) R0 R1 Sl Es J ltac:(lia) Pd Ma Mb).
   + apply both in T. destruct T as (T & S0). apply both in T. destruct T as (I1 & Q). apply Nat.leb_le in I1. apply Z.eqb_eq in Q. rewrite safe_e in S0.
     destruct i as [|i];[lia|].
     assert (EU:Z.of_nat (md k (S i))=U) by congruence.
     assert (L:ud k (S i)=md k (S i)).
     { exact (profile_tie k (S i) (md k (S i)) (md k (S i)-1) K ltac:(lia) ltac:(lia) (safe_test k (S (S (S i))) (md k (S i)-1) (U-1)%Z X K EX ltac:(lia) S0)). }
     assert (N:9<=md k (S i)) by lia. destruct (slot_at _ _ EU N) as (Sl & Es).
     assert (Nl:isLow (profile k (S i)) (amount k (S i)) (ud k (S i)) (md k (S i))=false) by (apply low_met;rewrite L;apply le_n).
     split;[unfold okRow;rewrite Nl;discriminate|]. split;[rewrite L;exact EU|]. split;[rewrite L;exact N|].
     intro fr. cbn [nextF]. rewrite Cut. cbn [negb andb]. unfold rowP,rowX. rewrite Nl.
     assert (H1:(12+Z.of_nat (S i)=13+Z.of_nat i)%Z) by lia. rewrite H1 in *.
     destruct fr;cbn [isF1].
     * exact (lin3w12_guards.tie_free k i (md k (S i)) _ FE (thirdLength (md k (S i))) (slotOf U) ltac:(lia) eq_refl L R0 R1 Sl Es ltac:(discriminate)).
     * exact (lin3w12_guards.tie_free_F1 k i (md k (S i)) _ (thirdLength (md k (S i))) (slotOf U) ltac:(lia) eq_refl L R0 R1 Sl Es).
     * exact (lin3w12_guards.tie_free k i (md k (S i)) _ FV (thirdLength (md k (S i))) (slotOf U) ltac:(lia) eq_refl L R0 R1 Sl Es ltac:(discriminate)).
 - pose proof (lin3xe2_test.oddS_low _ _ _ _ _ T) as L9.
   destruct (lin3xe2_test.odd_rowS k (S (S i)) _ _ U M X (Z.to_nat U) _ K R EX ltac:(lia) EM T) as ((h & Eh & S0) & Od & J & B & Ov & Cap & Tl & Pd & Ma & Mb).
   assert (Eu:ud k i=Z.to_nat U).
   { rewrite Eh in *. exact (limit_low k i (md k i) h K I ltac:(lia) (profile_safe k i h K I S0) Ov). }
   assert (O:lin3xe2_row.oddRow (profile k i) (amount k i) (ud k i) (md k i)).
   { rewrite Eu. unfold lin3xe2_row.oddRow. split;[exact Od|]. split;[exact J|]. split;[exact Cap|]. split;[exact Tl|]. split;[exact Pd|exact (conj Ma Mb)]. }
   assert (G:lin3xe2_row.ready (profile k i) (amount k i) (ud k i) (3+i)).
   { apply (lin3xe2_row.ready_prof k i (md k i) K I);change (limitAt (profile k i) (amount k i) (md k i)) with (ud k i);rewrite Eu;[lia|exact B]. }
   assert (VU:Z.of_nat (ud k i)=U) by (rewrite Eu;lia).
   split;[intros _;exact (conj G O)|]. split;[exact VU|]. split;[lia|].
   intro fr. cbn [nextF]. unfold rowP,rowX. rewrite (low_true (profile k i) (amount k i) (ud k i) (md k i) ltac:(rewrite Eu;lia) ltac:(rewrite Eu;exact Tl)),<-(odd_front _ _ VU).
   exact (lin3xe2_row.low_free _ _ _ _ _ G O _ fr R0 R1).
Qed.
(* All the rows from row four up, by induction over the list. *)
Theorem up_list k X tb : 7<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X -> (forall j,tb j=direct k X j) ->
 forall us i M f,i+length us+5<=k -> Z.of_nat (md k i)=M -> upT k X tb i M us=true ->
 (forall a,i<=a<i+length us -> okRow (profile k a) (amount k a) (ud k a) (md k a) (3+a)) /\
 rowsAll2 (12+Z.of_nat i) (dP (profile k i)) (f,3) (List.map (rowP k) (List.seq i (length us))) (List.map (fun g=>(g,3)) (upF f M us)).
Proof.
 intros K Kb EX Tb. induction us as [|[U kd] us IH];intros i M f I EM T.
 - split;[intros a A;cbn [length] in A;lia|exact Logic.I].
 - cbn [upT length] in T,I. apply both in T. destruct T as (T & Tr). rewrite Tb in T.
   destruct (up_row k X i U M kd K ltac:(lia) Kb EX EM T) as (O & V & N & F).
   assert (EM':Z.of_nat (md k (S i))=((U-9)/4)%Z) by (rewrite md_next;exact (length_at _ _ V N)).
   destruct (IH (S i) _ (nextF f U M kd) ltac:(lia) EM' Tr) as (A & B). split.
   + intros a Ha. cbn [length] in Ha. destruct (Nat.eq_dec a i) as [->|Ne];[exact O|exact (A a ltac:(lia))].
   + cbn [length List.seq List.map upF]. cbv zeta. unfold rowP at 1.
     refine (rowX_cons _ _ _ _ _ _ _ _ _ (F f) _). rewrite lin3w01_ties.scale_next in B.
     replace (12+Z.of_nat i+1)%Z with (12+Z.of_nat (S i))%Z by lia. exact B.
Qed.
Theorem third_oddS k U3 M X : 7<=k -> pK k=X -> Z.of_nat (thirdLength (horizonX k))=M -> lin3xe2_test.oddRowS k (direct k X 1) U3 M X=true ->
 Z.of_nat (horizonY k)=U3 /\ lin3w36_third.thirdOdd k.
Proof.
 intros K EX EM T. pose proof (lin3xe2_test.oddS_low _ _ _ _ _ T) as L9.
 destruct (lin3xe2_test.odd_rowS k 1 _ _ U3 M X (Z.to_nat U3) _ K (row_third k K) EX ltac:(lia) EM T) as ((h & Eh & S0) & Od & J & B & Ov & Cap & Tl & Pd & Ma & Mb).
 rewrite Eh in *. set (d:=d4K k 0 0 0) in *. set (r:=thirdValue k 0) in *.
 destruct (computed_third k K) as (_ & L & Q).
 assert (Lo:(h<horizonY k)%nat) by (apply (proj1 (Q h ltac:(lia)));exact (third_safe k h K S0)).
 assert (Up:~(S h<horizonY k)%nat).
 { intro J2. pose proof (lin3e653_find.limit_spec d r (thirdLength (horizonX k))) as (_ & _ & Pr).
   change (limitAt d r (thirdLength (horizonX k))) with (horizonY k) in Pr. specialize (Pr (S h) J2).
   change (dM d) with ((4^Z.of_nat (PL k 3)-(12*Z.of_nat (PL k 3)+16))/4)%Z in Pr. change (dP d) with (PL k 3) in Ov.
   pose proof (Z.mul_div_le (4^Z.of_nat (PL k 3)-(12*Z.of_nat (PL k 3)+16)) 4 ltac:(lia)) as Dv.
   revert Pr Ov Dv. generalize (rowPrice d r (S h)) ((4^Z.of_nat (PL k 3)-(12*Z.of_nat (PL k 3)+16))/4)%Z (4^Z.of_nat (PL k 3))%Z (PL k 3).
   clear. intros. lia. }
 assert (E:horizonY k=S h) by lia. split;[rewrite E;lia|].
 unfold lin3w36_third.thirdOdd. cbv zeta. rewrite E. fold d r. change (dP d) with (PL k 3) in *.
 split;[exact Od|]. split;[exact J|]. split;[lia|]. split;[exact Cap|]. split;[exact Tl|]. split;[exact Pd|exact (conj Ma Mb)].
Qed.
Theorem third_row k X U M kd : 7<=k -> pK k=X -> Z.of_nat (thirdLength (horizonX k))=M -> thirdT k X U M kd (direct k X 1)=true ->
 okThird k /\ Z.of_nat (horizonY k)=U /\ 9<=horizonY k /\ forall fr,freeAt 11 (row3 k) (fr,3) (nextF fr U M kd,3).
Proof.
 intros K EX EM T.
 assert (R0:rOK 11) by (unfold rOK;lia). assert (R1:rOK (11+1)) by (unfold rOK;lia). pose proof (row_third k K) as R.
 destruct kd;cbn [thirdT] in T.
 - apply both in T. destruct T as (B & P). rewrite cut_e in P. pose proof (cut_low _ _ _ _ _ P) as Lo.
   destruct (cut_facts k 1 (Z.to_nat U) _ U M X K EX ltac:(lia) EM P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
   destruct (third_cut k h K ltac:(rewrite <-Eh;exact J) S0 H1) as (Eu & Ex & Pd). rewrite <-Eh in Eu.
   assert (V3:Z.of_nat (horizonY k)=U) by (rewrite Eu;lia).
   assert (Nl:isLow (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k))=false) by (apply low_paid;exact Pd).
   split;[right;split;[exact Ex|unfold okRow;rewrite Nl;discriminate]|]. split;[exact V3|]. split;[rewrite Eu;exact N|].
   intro fr. cbn [nextF]. rewrite (proj2 (Z.ltb_lt U M) ltac:(lia)). cbn [negb andb]. unfold row3,rowX. rewrite Ex,Nl.
   destruct (cut_marks k 1 _ _ (horizonY k) _ h K R ltac:(congruence) H2 H3 Zr ltac:(rewrite Eu;exact N) ltac:(rewrite Eu;exact J)) as (Ma & Mb).
   destruct (slot_at _ _ V3 ltac:(rewrite Eu;exact N)) as (Sl & Es).
   exact (lin3w12_rowg.cut_three k 11 fr _ _ K R0 R1 Sl Es ltac:(rewrite Eu;exact J) ltac:(pose proof (big_up _ _ _ V3 B);lia) Pd Ma Mb).
 - pose proof (lin3xe2_test.oddS_low _ _ _ _ _ T) as L9.
   destruct (third_oddS k U M X K EX EM T) as (V & O3). pose proof (lin3w36_third.extra_odd k O3) as Ex.
   destruct O3 as (Od & J & B & Cap & Tl & Pd & Ma & Mb). cbv zeta in *.
   assert (O:lin3xe2_row.oddRow (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k))).
   { unfold lin3xe2_row.oddRow. split;[exact Od|]. split;[exact J|]. split;[exact Cap|]. split;[exact Tl|]. split;[exact Pd|exact (conj Ma Mb)]. }
   pose proof (lin3xe2_row.ready_third k K J B) as G.
   split;[right;split;[exact Ex|intros _;exact (conj G O)]|]. split;[exact V|]. split;[lia|].
   intro fr. cbn [nextF]. unfold row3,rowX. rewrite Ex,(low_true (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k)) ltac:(lia) Tl),<-(odd_front _ _ V).
   exact (lin3xe2_row.low_free _ _ _ _ _ G O _ fr R0 R1).
 - rewrite lin3w54_wfast.evenRow_e in T. pose proof (lin3w54_wlevel.even_low _ _ _ _ _ T) as L9.
   destruct (lin3w54_wlevel.thirdSpent_ok k U M X K EX EM T) as (V & S3).
   split;[left;exact S3|]. split;[exact V|]. split;[lia|].
   intro fr. cbn [nextF]. unfold row3. rewrite (lin3w54_third.extra_even k S3). exact (lin3w54_spent.spent_free k K S3 11 fr R0 R1).
Qed.
(* Row two: paid, or unpaid with either parity (lin3xd7_root.lowRow). *)
Definition secondIs k (U2:Z) (f2:lin3f27_link.front) (w2:lin3f27_fold.rowD) : Prop :=
 Z.of_nat (horizonX k)=U2 /\ lin3e786_test.secondOK k=true /\ (let '(d,_,_,_,_):=w2 in dP d=Pnx (upperP k)) /\
 lin3f27_fold.rowsGrow [w2]<=lin3f27_fold.rowsGrow [lin3i48_shape.secondRow k] /\ (forall fr,freeAt 10 w2 (fr,3) (f2,3)) /\
 ((w2=lin3i48_shape.secondRow k /\ lin3e786_switch.secondToll k=true) \/
  (w2=lin3v18_second.secondLow k /\ lin3e786_switch.secondToll k=false /\ lin3v18_second.lowOK k)).
Theorem second_paid k X F U2 : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> bigT k U2=true -> cutT k 0 U2 (F+1) X=true ->
 secondIs k U2 (frontOf (slotOf U2)) (lin3i48_shape.secondRow k).
Proof.
 intros K EX EF B P. pose proof (cut_low _ _ _ _ _ P) as Lo.
 destruct (cut_facts k 0 (Z.to_nat U2) (S (finalK k)) U2 (F+1)%Z X K EX ltac:(lia) ltac:(lia) P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & J).
 destruct (second_cut k h K S0 H1) as (Eu & _ & Tl & Ok). rewrite <-Eh in Eu.
 assert (V2:Z.of_nat (horizonX k)=U2) by (rewrite Eu;lia).
 split;[exact V2|]. split;[exact Ok|]. split;[reflexivity|]. split;[apply le_n|]. split;[|left;exact (conj eq_refl Tl)]. intro fr.
 pose proof (row_second k K) as R. pose proof (row_paid k 0 _ _ (S h) K R H1) as Pd. rewrite <-Eh,<-Eu in Pd.
 destruct (cut_marks k 0 _ _ (horizonX k) (S (finalK k)) h K R ltac:(congruence) H2 H3 Zr ltac:(rewrite Eu;exact N) ltac:(rewrite Eu;exact J)) as (Ma & Mb).
 destruct (slot_at _ _ V2 ltac:(rewrite Eu;exact N)) as (Sl & Es).
 exact (lin3w12_rowg.cut_two k 10 fr _ _ K ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) Sl Es ltac:(rewrite Eu;exact J)
   ltac:(pose proof (big_up _ _ _ V2 B);lia) Pd Ma Mb).
Qed.
Theorem second_unpaid k U2 f2 : lin3xd7_root.lowRow k U2 f2 -> secondIs k U2 f2 (lin3v18_second.secondLow k).
Proof.
 intros (E2 & Tl & S2 & Ok & Xm & Fre). split;[exact E2|]. split;[exact S2|]. split;[reflexivity|]. split;[|split;[exact Fre|right;exact (conj eq_refl (conj Tl Ok))]].
 pose proof (lin3v18_facew.low_grow k 0 Xm) as G. unfold lin3v18_facew.rowsW,lin3i48_shape.rowsOf in G.
 revert G. generalize (lin3v18_second.secondLow k) (lin3i48_shape.secondRow k). intros [[[[d r] u] m] v] [[[[d' r'] u'] m'] v'].
 cbn [lin3f27_fold.rowsGrow]. lia.
Qed.
