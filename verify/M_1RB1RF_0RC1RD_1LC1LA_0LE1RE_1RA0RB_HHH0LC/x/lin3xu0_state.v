From L3 Require lin3xw3_low lin3e227_upper lin3e570_row lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e765_back lin3e768_choose lin3e671_law lin3e668_law lin3e786_switch lin3e786_test lin3f27_fold lin3f27_link lin3f34_rows lin3i04_rows lin3i23_rows lin3i42_link lin3i48_shape lin3i49_final lin3i49_rows lin3w01_ties lin3w03_size lin3w11_rows lin3w12_guards lin3w12_rowg lin3w36_third lin3w54_third lin3w54_spent lin3w54_wlevel lin3w54_wfast lin3xd7_root lin3v18_second lin3v18_facew lin3e566_law lin3e41_fin lin3e565_tail lin3e586_gain lin3w48_c_w36_test lin3w48_c_w18_low lin3w48_c_w12_level lin3w48_c_w11_tests lin3xe2_row lin3xe2_rows lin3e83_law lin3xe2_test lin3xe2_num lin3xt0_tall lin3w48_c_w24_two lin3w24_tight lin3w35_second lin3e729_ready lin3e729_row lin3f57_third lin3f58_third lin3f59_rows lin3e648_initial lin3e763_facts lin3e668_law lin3e735_plain lin3e695_line lin3f61_toll lin3v18_second.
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
From L3 Require lin3f27_fold lin3w12_guards lin3w01_tiesb lin3w01_ties lin3i12_rows lin3i12_fee lin3i41_prices lin3i43_slots lin3i49_form lin3v11_tie lin3v11_tierows.
(* lin3xu0_state (stage lin3xu0, ROWGEN): THE STATE OF A ROW, ONE TEST AND ONE THEOREM FOR EVERY ROW INDEX j.
   rstate: Paid (toll paid two markers below the half one) | Tall (toll paid at the half marker only) | Tie (date = deadline) | Odd (unpaid, odd date) | Spent (unpaid, 2 mod 4) | Carry (unpaid, 0 mod 4).
   b = true: the row BELOW is Carry, so this row's deadline is one later (rowV); then its marker 0 is saved, or gone with the numbers a gone row needs (raisedOK, proved from lin3exv's exact link, no test).
   rowS k X b U M st e  = the boolean test of row j on its entry e = direct k X j; row_sound: test -> date, facts (Fact), and the row as a link; rows_sound: any list of rows, by induction on the list. *)
From L3 Require Import lin3w48_pow lin3w11_mass.
From L3 Require lin3xe6_ap lin3w48_c_w18_two lin3xu0_row lin3xu0_walk lin3exv_edge lin3exv_dates lin3exv_num lin3xi2_num lin3xt0_num lin3w03_size lin3e771_retry.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Inductive rstate := Paid | Tall | Tie | Odd | Spent | Carry.
(* cap: 2 price <= 11 tops, on an entry *)
Definition cap5E (e:ent) (U I X:Z) : bool := (0<=?X)%Z &&& leZ (mulU (2,0)%Z (mulU (gUe e U I) (eKU e))) (mulD (11,0)%Z (eTD e)).
Lemma cap5_e k j U I X : cap5E (direct k X j) U I X=lin3xi2_num.cap5T k j U I X. Proof. entry cap5E lin3xi2_num.cap5T. Qed.
Definition carryT k (e:ent) (U M X:Z) : bool :=
 safeE e (U-1) X &&& over3E e U (U/2) X &&& cap5E e U (U/2) X &&& zeroE e (M-1) X &&& (U mod 4=?0)%Z &&& (U+2<=?M)%Z &&& bigT k U.
(* odd dates, prices from 5/16 top to AP (lin3xe6_ap: 8 tops), any row *)
Definition oddW k (e:ent) (U M X:Z) : bool := (U mod 2=?1)%Z &&& (U+2<=?M)%Z &&& bigT k U &&& safeE e (U-1) X &&& over3E e U (U/2) X &&& (if lin3xe6_ap.underAE e U (U/2) X then true else underE e U (U/2) X)
 &&& highE e (U+1) ((U+1)/2) X &&& highE e (U+1) ((U+1)/2-2) X &&& zeroE e (M-1) X.
Definition testS k (e:ent) (U M X:Z) (st:rstate) : bool := match st with
 | Paid => bigT k U &&& cutE e U M X
 | Tall => lin3xt0_num.tallT k e U M X
 | Tie => (9<=?U)%Z &&& (U=?M)%Z &&& safeE e (U-1) X
 | Odd => if lin3xe2_test.oddRowS k e U M X then true else oddW k e U M X
 | Spent => lin3w54_wfast.evenRowE k e U M X
 | Carry => carryT k e U M X end.
Definition raiseT (b:bool) (e:ent) (M X:Z) (st:rstate) : bool := if b then match st with Paid => true | Tie => false | _ => zeroE e M X end else true.
Definition rowS k (e:ent) (X:Z) (b:bool) (U M:Z) (st:rstate) : bool := raiseT b e M X st &&& testS k e U M X st.
Definition nextS (f:lin3f27_link.front) (U:Z) (st:rstate) : lin3f27_link.front := match st with
 | Paid | Tall => frontOf (slotOf U)
 | Tie => if isF1 f then lin3w12_guards.backF1 (slotOf U) else frontOf (slotOf U)
 | Odd => lin3xe2_num.oddFront U | Spent => F1 | Carry => FE end.
Definition lim k j (b:bool) : nat := if b then S (rM k j) else rM k j.
Definition rowV k j (b:bool) (st:rstate) : lin3f27_fold.rowD := let d:=rD k j in let r:=rR k j in let x:=rU k j in let m:=lim k j b in match st with
 | Paid | Tall | Tie => (d,r,x,m,lin3e729_caller.returnFields d r x)
 | Odd => lin3xe2_row.lowOf d r x m
 | Spent => (d,r,S x,m,lin3f34_rows.paidFields (dP d) (rowPrice d r x) (lin3e767_fund.slotFee d r x))
 | Carry => (d,r,S x,m,lin3xu0_walk.bareSlot k j) end.
Definition Fact k j (st:rstate) : Prop := let d:=rD k j in let r:=rR k j in let x:=rU k j in let m:=rM k j in match st with
 | Paid | Tall => x<m /\ (tollL (dP d)<=rowPrice d r x)%Z
 | Tie => x=m
 | Odd => lin3xe2_row.ready d r x (S j) /\ lin3xe2_row.oddRow d r x m
 | Spent => lin3xu0_walk.evenRow d r x m /\ x mod 4=2 /\ (15*lin3e772_index.chargeAt (dP d) (rowPrice d r x)<=352*4^Z.of_nat (dP d))%Z
 | Carry => lin3xu0_walk.evenRow d r x m /\ x mod 4=0 /\ (2*rowPrice d r x<=11*4^Z.of_nat (dP d))%Z /\ (15*lin3e772_index.chargeAt (dP d) (rowPrice d r x)<=352*4^Z.of_nat (dP d))%Z end.
Definition raisedOK k j : Prop := let d:=rD k j in let r:=rR k j in (valueAt d r (rM k j) 0<=AP (dP d))%Z \/ lin3exv_edge.spentMark d r (rM k j).
Lemma tie_slot_F1 d r u j s : lin3e42_fast.RegA (dP d) -> dP d mod 4=0 -> (2<=dlam d)%Z -> s<=3 -> u=lin3e565_seed.thirdDate j+s -> lin3f59_rows.basicRow (d,r,u,u,lin3e729_caller.returnFields d r u) ->
 lin3v11_tie.botOKG2 (dP d) (F1,3) (lin3e729_caller.returnFields d r u) /\ lin3v11_tie.botG2 (F1,3) (lin3e729_caller.returnFields d r u)=(lin3w12_guards.backF1 s,3).
Proof.
 intros R D4 Lm S U B. pose proof (proj1 (lin3w12_rowg.slot_any d r j s u R D4 Lm S U (fun a A=>lin3i12_fee.basic_early _ _ _ _ _ a B A))) as Bw.
 destruct s as [|[|[|[|s]]]].
   - rewrite Nat.add_0_r in U.
     destruct (lin3i12_rows.none_bottom d r j R D4 Lm) as [F T].
     { intros a A. rewrite <-U in A. exact (lin3i12_fee.basic_early _ _ _ _ _ a B A). }
     rewrite <-U in F. rewrite F. split;[exact (conj T Logic.I)|reflexivity].
   - assert (Y:u=Datatypes.S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u))).
     { rewrite (lin3w01_ties.len_of u j 1) by (clear - U;unfold lin3e565_seed.thirdDate in U;lia). clear - U. lia. }
     destruct (lin3i12_fee.basic_fee _ _ _ _ _ B Lm Y) as (n & y & F & By & Rn & _). rewrite F. split.
     + split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|exact By].
     + cbn [lin3v11_tie.botG2 lin3i42_link.botG fst snd]. rewrite Rn. reflexivity.
   - rewrite U in Bw |- *. rewrite (lin3i49_form.ret_cut d r j 2 ltac:(clear;lia)),(lin3i41_prices.fields_word d r j Lm) in Bw |- *.
     exact (lin3v11_tierows.slot_F1 _ _ _ None _ Bw D4).
   - rewrite U in Bw |- *. rewrite (lin3i49_form.ret_cut d r j 3 ltac:(clear;lia)),(lin3i43_slots.fields_pair d r j Lm) in Bw |- *.
     exact (lin3v11_tierows.slot_F1 _ _ _ (Some _) _ Bw D4).
   - exfalso. clear - S. lia.
Qed.
(* THE DATE IS THE DEADLINE, any row *)
Theorem tie_row k j mg fr h s : 7<=k -> j+4<=k -> rU k j=rM k j -> s<=3 -> rU k j=lin3e565_seed.thirdDate h+s -> rOK mg -> rOK (mg+1) ->
 freeAt mg (rD k j,rR k j,rU k j,rM k j,lin3e729_caller.returnFields (rD k j) (rR k j) (rU k j)) (fr,3) (if isF1 fr then lin3w12_guards.backF1 s else frontOf s,3).
Proof.
 intros K J L S U R0 R1. rewrite <-L. set (d:=rD k j) in *. set (r:=rR k j) in *. set (u:=rU k j) in *.
 pose proof (lin3xu0_row.row_basic k j K J) as B0. fold d r u in B0. rewrite <-L in B0. pose proof B0 as (_ & R & Pl & _).
 assert (U0:2<=u) by (rewrite U;unfold lin3e565_seed.thirdDate;lia). pose proof (lin3xu0_walk.lam2 k j K J) as Lm. fold d in Lm.
 pose proof (lin3xu0_row.row_wide k j K J) as Wd. fold d in Wd.
 destruct (lin3w12_rowg.slot_any d r h s u R (proj1 (proj2 Pl)) Lm S U (fun a A=>lin3i12_fee.basic_early _ _ _ _ _ a B0 A)) as (Bg & Fb).
 destruct fr;cbn [isF1].
 - refine (lin3w03_size.tie_gen mg d r u u _ (FE,3) (FE,3) (frontOf s,3) R0 R1 ltac:(lia) B0 ltac:(lia) _ _ _ Bg Fb);[exact (lin3w01_tiesb.gok_other FE (u/2) ltac:(discriminate))|exact (lin3w01_tiesb.gaps_other FE (u/2) ltac:(discriminate))].
 - apply (lin3w12_guards.tie_gen2 mg d r u u _ (F1,3) (F1,3) _ _ R0 R1 ltac:(lia) B0 ltac:(lia) (lin3w01_ties.gok_f1 _) (lin3w01_ties.gaps_f1 _));
   exact (proj1 (tie_slot_F1 d r u h s R (proj1 (proj2 Pl)) Lm S U B0)) || exact (proj2 (tie_slot_F1 d r u h s R (proj1 (proj2 Pl)) Lm S U B0)).
 - refine (lin3w03_size.tie_gen mg d r u u _ (FV,3) (FE,3) (frontOf s,3) R0 R1 ltac:(lia) B0 ltac:(lia) _ _ _ Bg Fb);[exact (lin3w01_ties.gok_fv (u/2))|exact (lin3w01_ties.gaps_fv (u/2) (lin3w01_ties.half_pos u U0))].
Qed.
(* ---- soundness *)
Lemma saved_pos k j u : 7<=k -> j+4<=k -> 2<=u -> (valueAt (rD k j) (rR k j) u 0<=AP (dP (rD k j)))%Z -> 0<wideMarker (rD k j) (rR k j) u.
Proof. intros K J U V. apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|exact V]. Qed.
Lemma lim_pos k j b : 7<=k -> j+4<=k -> 2<=rM k j -> 0<wideMarker (rD k j) (rR k j) (rM k j-1) -> (b=true -> (valueAt (rD k j) (rR k j) (rM k j) 0<=AP (dP (rD k j)))%Z) ->
 0<wideMarker (rD k j) (rR k j) (lim k j b-1).
Proof.
 intros K J M A B. destruct b;cbn [lim];[|exact A]. replace (S (rM k j)-1) with (rM k j) by lia. exact (saved_pos k j (rM k j) K J M (B eq_refl)).
Qed.
Section Sound.
Variables (k j:nat) (X U M:Z) (b:bool).
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Hypothesis Kb : (Z.of_nat k<=1000000)%Z.
Hypothesis EX : pK k=X.
Hypothesis EM : Z.of_nat (rM k j)=M.
Hypothesis Rs : b=true -> raisedOK k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation e := (direct k X j).
Definition Sound (st:rstate) : Prop := Fact k j st /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\
 forall fr,(b=true -> fr<>FV) -> linkAt (10+Z.of_nat j)%Z (rowV k j b st) (fr,3) (nextS fr U st,3).
Lemma rok0 : rOK (10+Z.of_nat j). Proof. unfold rOK. lia. Qed.
Lemma rok1 : rOK (10+Z.of_nat j+1). Proof. unfold rOK. lia. Qed.
Lemma zero_at u : Z.of_nat u=(M-1)%Z \/ Z.of_nat u=M -> zeroE e (Z.of_nat u) X=true -> (valueAt d r u 0<=AP (dP d))%Z.
Proof. intros _ T. rewrite zero_e in T. exact (row_zero k j d r u K (lin3xu0_row.row_is k j K J) (zero_test k j u _ X K EX eq_refl T)). Qed.
Lemma raise_zero st : st<>Paid -> raiseT b e M X st=true -> b=true -> (valueAt d r (rM k j) 0<=AP (dP d))%Z.
Proof. intros N T ->. apply zero_at;[right;exact EM|]. rewrite EM. destruct st;cbn [raiseT] in T;[contradiction|exact T|discriminate T|exact T|exact T|exact T]. Qed.
Theorem sound_paid : testS k e U M X Paid=true -> Sound Paid.
Proof.
 cbn [testS]. intro T. apply lin3xe2_num.both in T. destruct T as (B & P). rewrite cut_e in P. pose proof (lin3xe2_num.cut_low _ _ _ _ _ P) as Lo.
 pose proof (lin3xu0_row.row_is k j K J) as R.
 destruct (cut_facts k j (Z.to_nat U) (rM k j) U M X K EX ltac:(lia) EM P) as (h & Eh & S0 & H1 & H2 & H3 & Zr & N & Jm).
 pose proof (row_paid k j d r (S h) K R H1) as Pd.
 assert (Eu:rU k j=S h) by (exact (lin3xu0_row.row_date k j h K J ltac:(lia) S0 (lin3xu0_row.over_toll k j _ K J Pd))).
 assert (V:Z.of_nat (rU k j)=U) by (rewrite Eu;lia). pose proof (lin3xe2_num.big_up _ _ _ V B) as Bg.
 rewrite <-Eh,<-(eq_trans Eu (eq_sym Eh)) in Pd. assert (Jl:rU k j<rM k j) by (rewrite Eu;lia).
 destruct (cut_marks k j d r (rU k j) (rM k j) h K R Eu H2 H3 Zr ltac:(lia) Jl) as (Ma & Mb).
 split;[exact (conj Jl Pd)|]. split;[exact V|]. split;[lia|]. intros fr Nf. destruct (slot_at _ _ V ltac:(lia)) as (Sl & Es).
 pose proof (lin3xu0_row.row_clear k j (rU k j) K J Bg) as Cl. unfold rowV,lim,nextS. cbv zeta. destruct b.
 - destruct (Rs eq_refl) as [Sv|Gn].
   + apply lin3xt0_tall.free_link. apply (lin3xu0_walk.cut_row k j (S (rM k j)) K J Jl ltac:(lia) Pd Cl _ _ Sl Es _ _ Ma);[|exact rok0|exact rok1].
     replace (S (rM k j)-1) with (rM k j) by lia. exact (saved_pos k j (rM k j) K J ltac:(lia) Sv).
   + exact (lin3xu0_walk.gone_row k j K J Jl (rM k j) _ _ _ fr Jl Pd Cl Sl Es Ma Mb Gn (Nf eq_refl) rok0 rok1).
 - apply lin3xt0_tall.free_link. exact (lin3xu0_walk.cut_row k j (rM k j) K J Jl Jl Pd Cl _ _ Sl Es _ _ Ma Mb rok0 rok1).
Qed.
Theorem sound_tall : raiseT b e M X Tall=true -> testS k e U M X Tall=true -> Sound Tall.
Proof.
 intros Rz T. cbn [testS] in T. unfold lin3xt0_num.tallT in T. apply lin3xe2_num.both in T. destruct T as (B & T). pose proof (lin3xt0_num.tall_low _ _ _ _ T) as Lo.
 pose proof (lin3xu0_row.row_is k j K J) as R.
 destruct (lin3xt0_num.tall_facts k j (Z.to_nat U) (rM k j) U M X K EX ltac:(lia) EM T) as (h & Eh & S0 & H1 & Zr & N & Jm).
 pose proof (lin3w48_c_w24_two.row_toll k j d r (S h) (S h/2) K R (half_le _) H1) as Pd. change (tollL (dP d)<=rowPrice d r (S h))%Z in Pd.
 assert (Eu:rU k j=S h) by (exact (lin3xu0_row.row_date k j h K J ltac:(lia) S0 (lin3xu0_row.over_toll k j _ K J Pd))).
 assert (V:Z.of_nat (rU k j)=U) by (rewrite Eu;lia). pose proof (lin3xe2_num.big_up _ _ _ V B) as Bg.
 rewrite <-Eu in Pd. assert (Jl:rU k j<rM k j) by (rewrite Eu;lia).
 split;[exact (conj Jl Pd)|]. split;[exact V|]. split;[lia|]. intros fr Nf. destruct (slot_at _ _ V ltac:(lia)) as (Sl & Es).
 pose proof (lin3xu0_row.row_clear k j (rU k j) K J Bg) as Cl. unfold rowV,nextS. cbv zeta.
 apply (lin3xu0_walk.tall_row k j (lim k j b) K J Jl ltac:(unfold lim;destruct b;lia) Pd _ _ Sl Es _ fr);[|exact rok0|exact rok1].
 pose proof (raise_zero Tall ltac:(discriminate) Rz) as Rz'. unfold lim. destruct b;[replace (S (rM k j)-1) with (rM k j) by lia;exact (Rz' eq_refl)|].
 exact (row_zero k j d r _ K R Zr).
Qed.
Theorem sound_tie : raiseT b e M X Tie=true -> testS k e U M X Tie=true -> Sound Tie.
Proof.
 intros Rz T. unfold Sound. destruct b;[discriminate Rz|]. cbn [testS] in T. apply lin3xe2_num.both in T. destruct T as (T & S0). apply lin3xe2_num.both in T. destruct T as (N9 & Q).
 apply Z.leb_le in N9. apply Z.eqb_eq in Q. rewrite safe_e in S0.
 assert (L:rU k j=rM k j).
 { apply (lin3xu0_row.row_tie k j (rM k j-1) K J ltac:(lia)). exact (safe_test k j (rM k j-1) (U-1)%Z X K EX ltac:(lia) S0). }
 assert (V:Z.of_nat (rU k j)=U) by (rewrite L;lia).
 split;[exact L|]. split;[exact V|]. split;[lia|]. intros fr _. destruct (slot_at _ _ V ltac:(lia)) as (Sl & Es). unfold rowV,lim,nextS. cbv zeta.
 apply lin3xt0_tall.free_link. pose proof (tie_row k j _ fr _ _ K J L Sl Es rok0 rok1) as G. destruct (isF1 fr);exact G.
Qed.
Definition oddP (u m:nat) : Prop :=
 (exists h,u=S h /\ safeN k j h) /\ u mod 2=1 /\ S u<m /\ 2*(16*k+80)<=u /\
 (4^Z.of_nat (dP d)<=4*rowPrice d r u)%Z /\ (rowPrice d r u<=AP (dP d))%Z /\ (rowPrice d r u<tollL (dP d))%Z /\
 (tollL (dP d)<=rowPrice d r (S u))%Z /\ wideMarker d r (S u)+2<=S u/2 /\ 0<wideMarker d r (m-1).
Theorem oddW_facts u m : Z.of_nat u=U -> Z.of_nat m=M -> oddW k e U M X=true -> oddP u m.
Proof.
 intros EU EM' T. unfold oddP. pose proof (lin3xu0_row.row_is k j K J) as R. unfold oddW in T. do 8 (apply lin3xe2_num.both in T;let A:=fresh "A" in destruct T as (T & A)).
 rewrite safe_e in A4. rewrite over3_e in A3. rewrite high_e in A1,A0. rewrite zero_e in A.
 apply Z.eqb_eq in T. apply Z.leb_le in A6. unfold bigT in A5. apply Z.leb_le in A5.
 destruct u as [|h];[exfalso;lia|].
 pose proof (half_le (S h)) as Hf. pose proof (half_le (S (S h))) as Hf2.
 assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 assert (E3:Z.of_nat (S (S h)/2)=((U+1)/2)%Z) by (rewrite Nat2Z.inj_div;f_equal;lia).
 assert (M2:S h mod 2=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,EU;exact T).
 assert (Q:4<=S (S h)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (lin3w48_c_w18_two.row_over3 k j _ _ (S h) (S h/2) K R Hf (lin3w48_c_w18_two.over3_test k j (S h) (S h/2) _ _ X K EX EU E2 Hf A3)) as Ov.
 assert (CT:(valueAt d r (S h) (S h/2)<=AP (dP d))%Z /\ (valueAt d r (S h) (S h/2)<tollL (dP d))%Z).
 { rewrite lin3xe6_ap.underA_e in A2. destruct (lin3xe6_ap.underAT k j U (U/2) X) eqn:Un.
   - exact (lin3xe6_ap.row_underA k j _ _ (S h) (S h/2) K R Hf (lin3xe6_ap.underA_test k j (S h) (S h/2) _ _ X K EX EU E2 Hf Un)).
   - rewrite under_e in A2. exact (proj2 (lin3w48_c_w17_two.row_under k j _ _ (S h) (S h/2) K R Hf (lin3w48_c_w17_two.under_test k j (S h) (S h/2) _ _ X K EX EU E2 Hf A2))). }
 destruct CT as (Cap & Tl).
 split;[exists h;split;[reflexivity|exact (safe_test k j h (U-1)%Z X K EX ltac:(lia) A4)]|].
 split;[exact M2|]. split;[lia|]. split;[lia|]. split;[exact Ov|]. split;[exact Cap|]. split;[exact Tl|]. split.
 { apply (row_paid k j _ _ (S (S h)) K R). exact (high_test k j (S (S h)) (S (S h)/2) (U+1)%Z ((U+1)/2)%Z X K EX ltac:(lia) E3 Hf2 A1). }
 split.
 { apply (row_back k j _ _ (S (S h)) (S (S h)/2-2) K R);[lia|].
   exact (high_test k j (S (S h)) (S (S h)/2-2) (U+1)%Z ((U+1)/2-2)%Z X K EX ltac:(lia) ltac:(rewrite <-E3;lia) ltac:(lia) A0). }
 apply (row_wide k j _ _ (m-1) K R);[lia|]. exact (zero_test k j (m-1) (M-1)%Z X K EX ltac:(lia) A).
Qed.
Theorem sound_odd : raiseT b e M X Odd=true -> testS k e U M X Odd=true -> Sound Odd.
Proof.
 intros Rz T. cbn [testS] in T.
 assert (L9:(9<=U)%Z).
 { destruct (lin3xe2_test.oddRowS k e U M X) eqn:O;[exact (lin3xe2_test.oddS_low _ _ _ _ _ O)|]. unfold oddW in T. do 6 (apply lin3xe2_num.both in T;destruct T as (T & _)). apply lin3xe2_num.both in T. destruct T as (_ & T). unfold bigT in T. apply Z.leb_le in T. lia. } pose proof (lin3xu0_row.row_is k j K J) as R.
 assert (T':oddP (Z.to_nat U) (rM k j)) by (destruct (lin3xe2_test.oddRowS k e U M X) eqn:O;[exact (lin3xe2_test.odd_rowS k j d r U M X (Z.to_nat U) (rM k j) K R EX ltac:(lia) EM O)|exact (oddW_facts (Z.to_nat U) (rM k j) ltac:(lia) EM T)]).
 destruct T' as ((h & Eh & S0) & Od & Jm & B & Ov & Cap & Tl & Pd & Ma & Mb).
 assert (Eu:rU k j=Z.to_nat U) by (rewrite Eh in *;exact (lin3xu0_row.row_date k j h K J ltac:(lia) S0 (lin3xu0_row.over_quarter k j _ K J Ov))).
 assert (V:Z.of_nat (rU k j)=U) by (rewrite Eu;lia). rewrite <-Eu in Od,Jm,B,Cap,Tl,Pd,Ma.
 assert (O:lin3xe2_row.oddRow d r (rU k j) (rM k j)) by exact (conj Od (conj Jm (conj Cap (conj Tl (conj Pd (conj Ma Mb)))))).
 pose proof (lin3xu0_row.row_ready2 k j K J ltac:(lia) B) as G.
 assert (O2:lin3xe2_row.oddRow d r (rU k j) (lim k j b)).
 { refine (conj Od (conj _ (conj Cap (conj Tl (conj Pd (conj Ma _))))));[unfold lim;destruct b;lia|]. exact (lim_pos k j b K J ltac:(lia) Mb (raise_zero Odd ltac:(discriminate) Rz)). }
 split;[exact (conj G O)|]. split;[exact V|]. split;[lia|]. intros fr _. unfold rowV,nextS. cbv zeta. rewrite <-(lin3xe2_num.odd_front _ _ V).
 apply lin3xt0_tall.free_link. exact (lin3xe2_row.low_free _ _ _ _ _ G O2 _ fr rok0 rok1).
Qed.
Lemma mod_even x a : x mod 4=a -> a=0 \/ a=2 -> x mod 2=0.
Proof. intros E A. pose proof (Nat.div_mod_eq x 4). pose proof (Nat.div_mod_eq x 2). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). lia. Qed.
Lemma even_lim st x : st<>Paid -> raiseT b e M X st=true -> 2<=rM k j -> lin3xu0_walk.evenRow d r x (rM k j) -> lin3xu0_walk.evenRow d r x (lim k j b).
Proof.
 intros Np Rz M2 (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last). refine (conj Ev (conj _ (conj X12 (conj Cap (conj Tl (conj Toll (conj H0 _)))))));[unfold lim;destruct b;lia|].
 exact (lim_pos k j b K J M2 Last (raise_zero st Np Rz)).
Qed.
Theorem sound_spent : raiseT b e M X Spent=true -> testS k e U M X Spent=true -> Sound Spent.
Proof.
 intros Rz T. cbn [testS] in T. rewrite lin3w54_wfast.evenRow_e in T. pose proof (lin3w54_wlevel.even_low _ _ _ _ _ T) as L9. pose proof (lin3xu0_row.row_is k j K J) as R.
 destruct (lin3w54_wlevel.even_row k j d r U M X (Z.to_nat U) (rM k j) K R EX ltac:(lia) EM T) as ((h & Eh & S0) & M4 & Jm & B & Ov & Ch & Cap & Tl & Pd & Ma & Mb).
 assert (Eu:rU k j=Z.to_nat U) by (rewrite Eh in *;exact (lin3xu0_row.row_date k j h K J ltac:(lia) S0 (lin3xu0_row.over_quarter k j _ K J Ov))).
 assert (V:Z.of_nat (rU k j)=U) by (rewrite Eu;lia). rewrite <-Eu in M4,Jm,B,Cap,Tl,Pd,Ma,Ch.
 assert (X12:12<=rU k j) by lia.
 assert (O:lin3xu0_walk.evenRow d r (rU k j) (rM k j)) by exact (conj (mod_even _ 2 M4 (or_intror eq_refl)) (conj Jm (conj X12 (conj Cap (conj Tl (conj Pd (conj Ma Mb))))))).
 split;[exact (conj O (conj M4 Ch))|]. split;[exact V|]. split;[lia|]. intros fr _. unfold rowV,nextS. cbv zeta. apply lin3xt0_tall.free_link.
 exact (lin3xu0_walk.spent_row k j (lim k j b) K J ltac:(lia) (even_lim Spent _ ltac:(discriminate) Rz ltac:(lia) O) (lin3xu0_row.row_clear k j (S (rU k j)) K J ltac:(lia)) _ fr M4 rok0 rok1).
Qed.
Theorem sound_carry : raiseT b e M X Carry=true -> testS k e U M X Carry=true -> Sound Carry.
Proof.
 intros Rz T. cbn [testS] in T. unfold carryT in T. apply lin3xe2_num.both in T. destruct T as (T & TB). apply lin3xe2_num.both in T. destruct T as (T & TL). apply lin3xe2_num.both in T. destruct T as (T & TM).
 apply lin3xe2_num.both in T. destruct T as (T & TZ). apply lin3xe2_num.both in T. destruct T as (T & TC). apply lin3xe2_num.both in T. destruct T as (T & TO).
 rewrite safe_e in T. rewrite over3_e in TO. rewrite cap5_e in TC. rewrite zero_e in TZ. apply Z.eqb_eq in TM. apply Z.leb_le in TL.
 assert (Bz:(2*(16*Z.of_nat k+80)<=U)%Z) by (unfold bigT in TB;apply Z.leb_le;exact TB).
 pose proof (lin3xu0_row.row_is k j K J) as R. assert (Eu0:exists h,Z.of_nat (S h)=U) by (exists (Z.to_nat (U-1));lia). destruct Eu0 as (h & Eh).
 pose proof (half_le (S h)) as Hf. assert (E2:Z.of_nat (S h/2)=(U/2)%Z) by (rewrite Nat2Z.inj_div,Eh;reflexivity).
 pose proof (safe_test k j h (U-1)%Z X K EX ltac:(lia) T) as S0.
 pose proof (lin3w48_c_w18_two.row_over3 k j d r (S h) (S h/2) K R Hf (lin3w48_c_w18_two.over3_test k j (S h) (S h/2) _ _ X K EX Eh E2 Hf TO)) as Ov.
 destruct (lin3w48_c_w17_two.row_under k j d r (S h) (S h/2) K R Hf (lin3exv_num.cap_under k j (S h) (S h/2) _ _ X K EX Eh E2 Hf TC)) as (Ch & Cap & Tl).
 pose proof (lin3xi2_num.row_cap5 k j d r (S h) (S h/2) _ _ X K R EX Eh E2 Hf TC) as C5.
 change (valueAt d r (S h) (S h/2)) with (rowPrice d r (S h)) in Ov,Ch,Cap,Tl,C5.
 assert (Eu:rU k j=S h) by (exact (lin3xu0_row.row_date k j h K J ltac:(lia) S0 (lin3xu0_row.over_quarter k j _ K J Ov))).
 rewrite <-Eu in Ov,Ch,Cap,Tl,C5. assert (V:Z.of_nat (rU k j)=U) by (rewrite Eu;exact Eh).
 assert (M4:rU k j mod 4=0) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,V;exact TM).
 pose proof (mod_even _ 0 M4 (or_introl eq_refl)) as Ev. assert (Bg:2*(16*k+80)<=rU k j) by lia.
 destruct (lin3exv_dates.after_paid k j d r (rU k j) K R Ev ltac:(lia) Ov) as (Pd & Ma).
 pose proof (row_wide k j d r (rM k j-1) K R ltac:(lia) (zero_test k j (rM k j-1) (M-1)%Z X K EX ltac:(lia) TZ)) as Mb.
 assert (X12:12<=rU k j) by lia. assert (Jm:S (rU k j)<rM k j) by lia.
 assert (O:lin3xu0_walk.evenRow d r (rU k j) (rM k j)) by exact (conj Ev (conj Jm (conj X12 (conj Cap (conj Tl (conj Pd (conj Ma Mb))))))).
 split;[exact (conj O (conj M4 (conj C5 Ch)))|]. split;[exact V|]. split;[lia|]. intros fr _. unfold rowV,nextS. cbv zeta. apply lin3xt0_tall.free_link.
 exact (lin3xu0_walk.bare_row k j (lim k j b) K J ltac:(lia) (even_lim Carry _ ltac:(discriminate) Rz ltac:(lia) O) (lin3xu0_row.row_clear k j (S (rU k j)) K J ltac:(lia)) _ fr M4 C5 rok0 rok1).
Qed.
Theorem row_sound st : rowS k e X b U M st=true -> Sound st.
Proof.
 intro T. apply lin3xe2_num.both in T. destruct T as (Rz & T). destruct st;[exact (sound_paid T)|exact (sound_tall Rz T)|exact (sound_tie Rz T)|exact (sound_odd Rz T)|exact (sound_spent Rz T)|exact (sound_carry Rz T)].
Qed.
End Sound.
(* THE ROW AFTER A CARRY, any index: its marker 0 at the added date is saved or gone, never anything else (lin3exv: the exact link) *)
Theorem carry_raises k j : 7<=k -> S j+4<=k -> Fact k j Carry -> raisedOK k (S j).
Proof.
 intros K J (O & M4 & C5 & _). pose proof (lin3xw3_low.date_floor k (k-7) j ltac:(lia) ltac:(lia)) as F49. destruct O as (_ & _ & X12 & _). unfold raisedOK. cbv zeta.
 pose proof (lin3xu0_row.row_is k j K ltac:(lia)) as R. pose proof (lin3xu0_row.row_is k (S j) K J) as R'.
 pose proof (lin3exv_dates.extra_row k j _ _ _ _ (rU k j) K R R' M4 X12) as Lk. change (thirdLength (rU k j)) with (rM k (S j)) in Lk.
 refine (lin3exv_edge.extra_total k (S j) _ _ _ _ K R' _ Lk _).
 - cbn [lin3xu0_row.rM]. unfold lin3e565_tail.thirdLength. apply (Nat.div_le_lower_bound (rU k j-9) 4 2);lia.
 - rewrite <-(lin3xu0_row.row_size k j K ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (rD k j))) ltac:(lia) ltac:(lia)). lia.
Qed.
(* ---- ANY LIST OF ROWS, starting at any row j *)
Definition isCarry (st:rstate) : bool := match st with Carry => true | _ => false end.
Fixpoint rowsS k (X:Z) (tb:nat->ent) (j:nat) (b:bool) (M:Z) (us:list (Z*rstate)) : bool := match us with
 | nil => true | (U,st)::us' => rowS k (tb j) X b U M st &&& rowsS k X tb (S j) (isCarry st) ((U-9)/4)%Z us' end.
Fixpoint rowsFr (f:lin3f27_link.front) (us:list (Z*rstate)) : list lin3f27_link.front := match us with
 | nil => nil | (U,st)::us' => let g:=nextS f U st in g::rowsFr g us' end.
Fixpoint rowsV k (j:nat) (b:bool) (us:list (Z*rstate)) : list lin3f27_fold.rowD := match us with
 | nil => nil | (_,st)::us' => rowV k j b st::rowsV k (S j) (isCarry st) us' end.
Fixpoint Facts k (j:nat) (us:list (Z*rstate)) : Prop := match us with
 | nil => True | (U,st)::us' => Fact k j st /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\ Facts k (S j) us' end.
Lemma rowV_size k j b st : (let '(d,_,_,_,_):=rowV k j b st in dP d)=dP (rD k j).
Proof. destruct st;reflexivity. Qed.
Theorem rows_sound k X tb : 7<=k -> (Z.of_nat k<=1000000)%Z -> pK k=X -> (forall j,tb j=direct k X j) ->
 forall us j b M f,j+length us+3<=k -> Z.of_nat (rM k j)=M -> (b=true -> raisedOK k j) -> (b=true -> f<>FV) -> rowsS k X tb j b M us=true ->
 Facts k j us /\ linksAt (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (rowsV k j b us) (List.map (fun g=>(g,3)) (rowsFr f us)).
Proof.
 intros K Kb EX Tb. induction us as [|[U st] us IH];intros j b M f Ln EM Rs Nf T;[split;exact Logic.I|].
 cbn [rowsS length] in T,Ln. apply lin3xe2_num.both in T. destruct T as (T & Tr). rewrite Tb in T.
 destruct (row_sound k j X U M b K ltac:(lia) Kb EX EM Rs st T) as (F & V & N & Lk).
 assert (G:Facts k (S j) us /\ linksAt (10+Z.of_nat j+1)%Z (Pnx (dP (rD k j))) (nextS f U st,3) (rowsV k (S j) (isCarry st) us) (List.map (fun g=>(g,3)) (rowsFr (nextS f U st) us))).
 { destruct us as [|u0 us];[split;exact Logic.I|]. cbn [length] in Ln.
   rewrite <-(lin3xu0_row.row_next_size k j K ltac:(lia)). replace (10+Z.of_nat j+1)%Z with (10+Z.of_nat (S j))%Z by lia.
   refine (IH (S j) (isCarry st) _ (nextS f U st) ltac:(cbn [length];lia) (length_at _ _ V N) _ _ Tr).
   - intro C. destruct st;try discriminate C. exact (carry_raises k j K ltac:(lia) F).
   - intro C. destruct st;try discriminate C. discriminate. }
 destruct G as (Fs & Ls). split;[exact (conj F (conj V (conj N Fs)))|].
 cbn [rowsV rowsFr List.map]. cbv zeta. pose proof (rowV_size k j b st) as Sz. pose proof (Lk f Nf) as Lk0.
 cbn [linksAt]. destruct (rowV k j b st) as [[[[d r] u] m] v]. split;[exact Sz|]. split;[exact Lk0|exact Ls].
Qed.
