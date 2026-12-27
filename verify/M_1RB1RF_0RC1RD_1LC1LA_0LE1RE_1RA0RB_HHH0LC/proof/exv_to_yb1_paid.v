(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn
 e20_to_ex5_tie e229_to_e549_four e232_to_e493_land e259_to_i38_budget e267_to_e581_range e27_to_e28_merge e305_to_e311_small e30_to_e40_chk
 e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices
 e437_to_e566_core e445_to_i49_final e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e547_to_h17_limit e549_to_i12_two e565_to_exv_law
 e585_to_e684_depth e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e687_to_x04_spent e697_to_h22_four e734_to_x03_tape e736_to_x05_slot
 e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj exv_to_exv_rows exv_to_xy0_read f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i03_to_v13_slot
 i04_to_v06_grow i04_to_x47_face i12_to_w12_guards m1_to_m2_reent v06_to_v06_dates v18_to_w43_level v18_to_xf4_cut w12_to_w14_rootg w14_to_xf5_mark
 w22_to_xh1_guard w24_to_xs9_two w27_to_xt0_tall w41_to_xt7_root xe2_to_xs4_rows xi2_to_xu0_walk xs7_to_xw4_visit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation linkAt := lin3xt0_tall.linkAt.

Module lin3exv_dates.
(* From the price of a row to the start value of the next row, at the dates where an extra visit can occur (linked: see lin3exv_edge).
   extra_row : a row at a date u = 0 mod 4 (price x): the next row's marker 0 at the date thirdLength u = (u-9)/4 is four times x
   extra_root : root date C = 3 mod 4 (contact x): row two's marker 0 at the date finalK k + 1 is four times x
   ordinary_row : one date earlier the next row's marker 0 is at most 2 X, X = 4^P of that row
   ordinary_root : the same for row two after the root
   "Four times" is up to the small error that lin3exv_edge.four_between states. *)
Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper
 lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e570_row lin3e573_order lin3e659_bound lin3e9_unit lin3w11_mass lin3w11_rows
 lin3exv_law lin3exv_rows lin3exv_edge.
Local Open Scope Z_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lamT kapT tollL.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation contact := lin3x05_guard.contact.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Lemma quarter u : (u mod 4=0)%nat -> (12<=u)%nat -> exists t,(3<=t)%nat /\ u=(4*t)%nat /\ (u/2)%nat=(2*t)%nat /\ thirdLength u=(t-3)%nat.
Proof.
 intros M U. exists (u/4)%nat. pose proof (Nat.div_mod u 4 ltac:(lia)) as E. rewrite M in E. set (t:=(u/4)%nat) in *. clearbody t.
 assert (T:(3<=t)%nat) by lia. split;[exact T|]. split;[lia|]. split.
 - symmetry. apply (Nat.div_unique u 2 (2*t) 0);lia.
 - unfold lin3e565_tail.thirdLength. symmetry. apply (Nat.div_unique (u-9) 4 (t-3) 3);lia.
Qed.
Theorem extra_row k j d r d' r' u : (6<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (u mod 4=0)%nat -> (12<=u)%nat ->
 linked k (S j) (rowPrice d r u) (valueAt d' r' (thirdLength u) 0).
Proof.
 intros K R R' M U. destruct (quarter u M U) as (t & T & E & H & L). change (rowPrice d r u) with (valueAt d r u (u/2)). rewrite H,L,E. exact (row_linked k j d r d' r' t K R R' T).
Qed.
Theorem extra_root k d' r' : (6<=k)%nat -> isRow k 0 d' r' -> (rootDate k mod 4=3)%nat -> (12<=rootDate k)%nat ->
 linked k 0 (contact k) (valueAt d' r' (S (finalK k)) 0).
Proof.
 intros K R' M U. unfold lin3x05_guard.contact,lin3e259_index.markerAt,lin3e668_law.finalCall. cbv zeta.
 set (C:=rootDate k) in *. clearbody C. pose proof (Nat.div_mod C 4 ltac:(lia)) as E. rewrite M in E. set (t:=(C/4)%nat) in *. clearbody t.
 assert (T:(3<=t)%nat) by lia.
 assert (H:(2-2+(C+1)/2)%nat=(2*S t)%nat) by (symmetry;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique (C+1) 2 (2*S t) 0);lia).
 assert (L:S ((C-12)/4)=(S t-3)%nat) by (assert (Q:((C-12)/4)%nat=(t-3)%nat) by (symmetry;apply (Nat.div_unique (C-12) 4 (t-3) 3);lia);lia).
 rewrite H,L. replace C with (4*S t-1)%nat by lia. exact (root_linked k d' r' (S t) K R' ltac:(lia)).
Qed.
(* The ordinary last date. *)

Theorem ordinary_row k j d r d' r' h : (6<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (12<=h)%nat -> 4*rowPrice d r h<=4^Z.of_nat (dP d) ->
 valueAt d' r' (thirdLength (S h)-1) 0<=2*4^Z.of_nat (dP d').
Proof.
 intros K R R' H V. set (t:=(h/4)%nat). pose proof (Nat.div_mod h 4 ltac:(lia)) as E. fold t in E. pose proof (Nat.mod_upper_bound h 4 ltac:(lia)) as Rm.
 assert (T:(3<=t)%nat) by lia.
 assert (Q:(thirdLength (S h)-1)%nat=(t-3)%nat).
 { unfold lin3e565_tail.thirdLength. assert (Z:((S h-9)/4)%nat=(t-2)%nat) by (symmetry;apply (Nat.div_unique (S h-9) 4 (t-2) (h mod 4));lia). lia. }
 rewrite Q. pose proof (row_linked k j d r d' r' t K R R' T) as Lk.
 assert (Vu:valueAt d r (4*t) (2*t)<=rowPrice d r h).
 { change (rowPrice d r h) with (valueAt d r h (h/2)). apply mark_order;try lia.
   - exact (proj1 R).
   - unfold capital. rewrite (proj2 (proj2 (proj2 (proj2 R)))). exact (Z.lt_le_incl _ _ (massR_pos k j ltac:(lia))).
   - exact (half_le h).
   - apply (Nat.div_le_lower_bound h 2 (2*t));lia. }
 rewrite (proj1 (proj2 (proj2 (proj2 R)))) in V. rewrite (proj1 (proj2 (proj2 (proj2 R')))). exact (next_quarter k (S j) _ _ K Lk ltac:(lia)).
Qed.
(* The root's value one date before its date is at most 4^P/4. *)

Lemma root_quarter k Q : (6<=k)%nat -> (Q<rootDate k)%nat -> 4*valueAt (lowD k 3) (due k 0) Q ((Q+1)/2)<=4^Z.of_nat (upperP k).
Proof.
 intros K H. pose proof (proj1 (lin3e547_product.full_limit k Q) (proj1 (lin3e671_law.root_date k K) Q H)) as F.
 assert (J:((Q+1)/2<=Q \/ Q=0)%nat) by (destruct Q as [|Q];[right;reflexivity|left;apply Nat.div_le_upper_bound;lia]).
 unfold increase,lin3e259_index.markerAt in F. cbv zeta in F. rewrite Nat.sub_diag,Nat.add_0_l in F.
 assert (J2:((Q+1)/2<=Q)%nat) by (destruct J as [J| ->];[exact J|apply le_n]).
 pose proof (root_mass_at k Q ((Q+1)/2)%nat K J2) as E. unfold gainAt in E. change (lamT 0) with lam2 in E. rewrite <-E in F.
 rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form in F. change (kapT k 0) with (kap2K k) in F. change (lam2-1) with 68317413375 in F.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 revert F D. generalize (valueAt (lowD k 3) (due k 0) Q ((Q+1)/2)) ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)). clear. intros. lia.
Qed.
Theorem ordinary_root k d' r' : (6<=k)%nat -> isRow k 0 d' r' -> (12<=rootDate k)%nat -> valueAt d' r' (finalK k) 0<=2*4^Z.of_nat (dP d').
Proof.
 intros K R' H. unfold lin3e668_law.finalCall. set (t:=(rootDate k/4)%nat). pose proof (Nat.div_mod (rootDate k) 4 ltac:(lia)) as E. fold t in E.
 pose proof (Nat.mod_upper_bound (rootDate k) 4 ltac:(lia)) as Rm. assert (T:(3<=t)%nat) by lia.
 replace ((rootDate k-12)/4)%nat with (t-3)%nat by (apply (Nat.div_unique (rootDate k-12) 4 (t-3) (rootDate k mod 4));lia).
 pose proof (root_linked k d' r' t K R' T) as Lk. pose proof (root_quarter k (4*t-1) K ltac:(lia)) as V.
 replace ((4*t-1+1)/2)%nat with (2*t)%nat in V by (apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);lia).
 rewrite (proj1 (proj2 (proj2 (proj2 R')))). exact (next_quarter k 0 _ _ K Lk V).
Qed.
(* One date after an unpaid even date. *)
Lemma toll_ratio' k j : (6<=k)%nat -> AP (PL k (S (S j)))<tollL (PL k (S (S j))).
Proof. intro K. pose proof (lin3e318_ratio.toll_ratio _ (regPL k (S (S j)) ltac:(lia))) as TR. cbv zeta in TR. exact (proj1 (proj2 (proj2 TR))). Qed.
(* The two cases of the extra visit, for row three after an unpaid row two, and for row two after an occupied root. *)
Local Open Scope nat_scope.
End lin3exv_dates.

Module lin3xu0_state.
(* The state of a row, for every row index j. rstate: Paid (toll paid two markers below the half one) | Tall (toll paid at the half marker only) | Tie
   (date = deadline) | Odd (unpaid, odd date) | Spent (unpaid, 2 mod 4) | Carry (unpaid, 0 mod 4).
   b = true: the row below is Carry, so this row's deadline is one later (rowV); then its marker 0 is saved, or gone with the numbers a gone row needs
   (raisedOK).
   Fact k j st says what the numbers of row j are in state st, Sound what the row then does as a link. *)
Import Arith List ZArith NArith Lia Bool Individual62 ES_v3 lin3e83_law lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow
 lin3e227_upper lin3e659_bound lin3f10_guard lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row lin3w11_rows
 lin3w11_tests lin3w12_level lin3w48_fast lin3xe2_rows lin3w48_pow lin3w11_mass ListNotations.
Local Open Scope nat_scope.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation freeAt := lin3w12_guards.freeAt.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund
 lin3e729_caller.returnFields lin3e653_find.limitAt safeT zeroT highT.
Inductive rstate := Paid | Tall | Tie | Odd | Spent | Carry.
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
(* The date is the deadline, any row. *)
Theorem tie_row k j mg fr h s : 6<=k -> j+4<=k -> rU k j=rM k j -> s<=3 -> rU k j=lin3e565_seed.thirdDate h+s -> rOK mg -> rOK (mg+1) ->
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
(* Marker 0 is saved. *)
Lemma saved_pos k j u : 6<=k -> j+4<=k -> 2<=u -> (valueAt (rD k j) (rR k j) u 0<=AP (dP (rD k j)))%Z -> 0<wideMarker (rD k j) (rR k j) u.
Proof. intros K J U V. apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|exact V]. Qed.
Lemma lim_pos k j b : 6<=k -> j+4<=k -> 2<=rM k j -> 0<wideMarker (rD k j) (rR k j) (rM k j-1) -> (b=true -> (valueAt (rD k j) (rR k j) (rM k j) 0<=AP (dP (rD k j)))%Z) ->
 0<wideMarker (rD k j) (rR k j) (lim k j b-1).
Proof.
 intros K J M A B. destruct b;cbn [lim];[|exact A]. replace (S (rM k j)-1) with (rM k j) by lia. exact (saved_pos k j (rM k j) K J M (B eq_refl)).
Qed.
Section Sound.
Variables (k j:nat) (U:Z) (b:bool).
Definition Sound (st:rstate) : Prop := Fact k j st /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\
 forall fr,(b=true -> fr<>FV) -> linkAt (10+Z.of_nat j)%Z (rowV k j b st) (fr,3) (nextS fr U st,3).
End Sound.

(* Any list of rows, starting at any row j. *)
Definition isCarry (st:rstate) : bool := match st with Carry => true | _ => false end.
Lemma rowV_size k j b st : (let '(d,_,_,_,_):=rowV k j b st in dP d)=dP (rD k j).
Proof. destruct st;reflexivity. Qed.
End lin3xu0_state.

Module lin3xu0_arrive.
(* What the entry of a level leaves of the rows from row three up when each row is quiet (Paid, Tall, Tie or Odd): up_same for row four and every row
   above it, three_same for row three. *)
Import Individual62 lin3e223_place lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3f10_guard
 lin3f27_link lin3e41_fin lin3e653_start lin3e565_tail lin3e566_law lin3e570_row.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker horizonX horizonY lin3e93_sweep.p4 lin3e111_marg.BQ rowPrice tollL rowFund
 lin3e729_caller.returnFields lin3e653_find.limitAt.
Local Notation d3 k := (d4K k 0 0 0).
Local Notation r3 k := (thirdValue k 0).
Local Notation m3 k := (thirdLength (horizonX k)).
Import lin3xe2_rows lin3xu0_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Definition quiet (st:rstate) : bool := match st with Spent | Carry => false | _ => true end.
(* one row four or later, quiet *)
Theorem up_same k i st : quiet st=true -> Fact k (S (S i)) st -> rowV k (S (S i)) false st=rowP k i /\ okRow (profile k i) (amount k i) (ud k i) (md k i) (3+i).
Proof.
 intros Q F. unfold rowP. rewrite <-(lin3xu0_row.up_date k i),<-(lin3xu0_row.up_dead k i).
 change (profile k i) with (rD k (S (S i))). change (amount k i) with (rR k (S (S i))). set (j:=S (S i)) in *. change (3+i) with (S j). clearbody j.
 unfold okRow,rowX. destruct st;try discriminate Q;cbn [Fact] in F;cbv zeta in F.
 - rewrite (low_paid _ _ _ _ (proj2 F)). split;[reflexivity|discriminate].
 - rewrite (low_paid _ _ _ _ (proj2 F)). split;[reflexivity|discriminate].
 - rewrite (low_met (rD k j) (rR k j) (rU k j) (rM k j) (Nat.eq_le_incl _ _ (eq_sym F))). split;[reflexivity|discriminate].
 - destruct F as (G & O). pose proof O as (_ & J & _ & Tl & _). rewrite (low_true (rD k j) (rR k j) (rU k j) (rM k j) ltac:(lia) Tl). split;[reflexivity|intros _;exact (conj G O)].
Qed.
Lemma extra_false k : rM k 1<=rU k 1 \/ rU k 1 mod 2=1 \/ (tollL (PL k 3)<=rowPrice (d3 k) (r3 k) (horizonY k))%Z -> lin3e768_choose.extra k=false.
Proof.
 intro H. unfold lin3e768_choose.extra,lin3e768_choose.missing. cbv zeta. change (rM k 1) with (m3 k) in H. change (rU k 1) with (horizonY k) in H. destruct H as [H|[H|H]].
 - rewrite (proj2 (Nat.ltb_ge _ _) H). reflexivity.
 - rewrite H. rewrite andb_false_r. reflexivity.
 - change (dP (d3 k)) with (PL k 3). rewrite (proj2 (Z.ltb_ge _ _) H). apply andb_false_r.
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL
 lin3e270_range.span lin3e584_row.profile.
Theorem three_same k st : 6<=k -> st<>Carry -> Fact k 1 st -> rowV k 1 false st=row3 k /\ okThird k.
Proof.
 intros K N F. destruct st;try (exfalso;exact (N eq_refl));cbn [Fact] in F;cbv zeta in F.
 1,2:destruct F as (J & Pd);change (tollL (PL k 3)<=rowPrice (d3 k) (r3 k) (horizonY k))%Z in Pd;
  pose proof (extra_false k (or_intror (or_intror Pd))) as Ex;pose proof (low_paid (d3 k) (r3 k) (horizonY k) (m3 k) Pd) as Nl;
  (split;[unfold row3,rowX;rewrite Ex,Nl;reflexivity|right;split;[exact Ex|unfold okRow;rewrite Nl;discriminate]]).
 - pose proof (extra_false k (or_introl (Nat.eq_le_incl _ _ (eq_sym F)))) as Ex. change (horizonY k=m3 k) in F.
   pose proof (low_met (d3 k) (r3 k) (horizonY k) (m3 k) (Nat.eq_le_incl _ _ (eq_sym F))) as Nl.
   split;[unfold row3,rowX;rewrite Ex,Nl;reflexivity|right;split;[exact Ex|unfold okRow;rewrite Nl;discriminate]].
 - destruct F as (G & O). pose proof O as (Od & J & _ & Tl & _). pose proof (extra_false k (or_intror (or_introl Od))) as Ex.
   change (S (horizonY k)<m3 k) in J. pose proof (low_true (d3 k) (r3 k) (horizonY k) (m3 k) ltac:(lia) Tl) as Nl.
   split;[unfold row3,rowX;rewrite Ex,Nl;reflexivity|right;split;[exact Ex|intros _;exact (conj G O)]].
 - destruct F as (O & M4 & Ch). destruct O as (Ev & J & X12 & Cap & Tl & Toll & H0 & Last). pose proof (lin3ya2_lean.row_three_big k K ltac:(lia) M4) as Bg.
   assert (S3:lin3w54_third.thirdSpent k).
   { unfold lin3w54_third.thirdSpent. cbv zeta. change (horizonY k) with (rU k 1). split;[exact M4|]. split;[exact J|]. split;[lia|]. split;[exact Tl|]. split;[exact Cap|].
     split;[unfold lin3e774_residue.scale;exact Ch|]. split;[exact Toll|]. exact (conj H0 Last). }
   split;[|left;exact S3]. unfold row3. rewrite (lin3w54_third.extra_even k S3). unfold lin3f34_rows.paidRow. cbv zeta. rewrite (lin3i49_final.third_base k K). reflexivity.
Qed.
(* Row three in the state Carry. *)
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token lin3e257_exit.exitR
 lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL
 lin3e270_range.span lin3e584_row.profile.
Section CarryThree.
End CarryThree.
End lin3xu0_arrive.

Module lin3xv6_kind.
(* The kind of row j as a function of the level's own integers, and the cases in which this file does not turn the kind into a fact. Row j: 0 = row two,
   1 = row three, 2+i = row 4+i; x = rU k j its date, m = rM k j its deadline, y = its price at x, X = 4^P.
   next_paid : an unpaid row, at an even or an odd date, pays its toll one date later with two markers to spare (from the definition of the date alone:
   the price has passed the ceiling)
   zero_low : marker 0 at the last date before the deadline is saved, for every row
   fact_of : the kind of row j is a fact in the sense of lin3xu0_state, or one of row_low, row_miss, row_edge, row_high2, row_high0 holds. Later files
   have laws for these cases. *)
Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper
 lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e570_row lin3e573_order lin3e659_bound lin3e9_unit lin3w11_mass lin3w11_rows
 lin3exv_law lin3exv_rows lin3exv_edge lin3xu0_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Opaque lamT kapT tollL lin3e671_law.rootDate AP.
Definition price (k j:nat) : Z := rowPrice (rD k j) (rR k j) (rU k j).
Definition top (k j:nat) : Z := (4^Z.of_nat (dP (rD k j)))%Z.
Definition rowToll (k j:nat) : Z := tollL (dP (rD k j)).
Definition kindOf (k j:nat) : rstate := if rU k j=?rM k j then Tie else if (rowToll k j<=?price k j)%Z then Paid else
 if Nat.odd (rU k j) then Odd else if rU k j mod 4=?2 then Spent else Carry.
(* The cases that fact_of leaves out. *)
Definition row_miss (k j:nat) : Prop := rU k j<rM k j /\ (AP (dP (rD k j))<price k j<rowToll k j)%Z.
Definition row_edge (k j:nat) : Prop := S (rU k j)=rM k j /\ (price k j<=AP (dP (rD k j)))%Z.
Definition row_high2 (k j:nat) : Prop := S (rU k j)<rM k j /\ rU k j mod 4=2 /\ (price k j<=AP (dP (rD k j)))%Z /\ (352*top k j<15*lin3e772_index.chargeAt (dP (rD k j)) (price k j))%Z.
Definition row_high0 (k j:nat) : Prop := S (rU k j)<rM k j /\ rU k j mod 4=0 /\ (price k j<=AP (dP (rD k j)))%Z /\ (11*top k j<2*price k j)%Z.
Definition row_low (k j:nat) : Prop := rU k j<13.
Lemma tops P : 976<=P -> (24*Z.of_nat P+64<=4^Z.of_nat P)%Z.
Proof.
 intro H. replace P with (976+(P-976)) by lia. generalize (P-976). intro a. induction a as [|a IH].
 - rewrite Nat.add_0_r. change (Z.of_nat 976) with (4+972)%Z. rewrite Z.pow_add_r by lia. pose proof (Z.pow_gt_lin_r 4 972 ltac:(lia) ltac:(lia)). lia.
 - replace (Z.of_nat (976+S a)) with (1+Z.of_nat (976+a))%Z by lia. rewrite Z.pow_add_r by lia. lia.
Qed.
Lemma past_ceiling k j : 6<=k -> j+4<=k -> rU k j<rM k j -> (top k j<=8*price k j)%Z.
Proof.
 intros K J L. destruct (lin3xu0_row.date_stop k j K) as (_ & [E|D] & _);[lia|]. rewrite (lin3xu0_row.row_ceiling k j K) in D. unfold lin3e586_gain.ceiling in D.
 pose proof (tops _ (lin3xu0_row.row_wide k j K J)) as T. unfold top,price. set (X:=(4^Z.of_nat (dP (rD k j)))%Z) in *.
 pose proof (Z.div_mod (X-(12*Z.of_nat (dP (rD k j))+16)) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (X-(12*Z.of_nat (dP (rD k j))+16)) 4 ltac:(lia)). lia.
Qed.
Lemma before_ceiling k j u : 6<=k -> u<rU k j -> (4*rowPrice (rD k j) (rR k j) u<=top k j)%Z.
Proof. intros K L. destruct (lin3xu0_row.date_stop k j K) as (_ & _ & B). pose proof (B u L). pose proof (lin3xu0_row.row_money k j K). unfold top. lia. Qed.
Theorem next_paid k j d r u : 6<=k -> isRow k j d r -> 5<=u -> (4^Z.of_nat (dP d)<=8*rowPrice d r u)%Z ->
 (tollL (dP d)<=rowPrice d r (S u))%Z /\ wideMarker d r (S u)+2<=S u/2.
Proof.
 intros K R U V. pose proof (Nat.div_mod u 2 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as Ub. set (i:=u/2) in *.
 assert (I:2<=i) by lia. set (h:=S u/2).
 assert (Hh:(u mod 2=0 /\ h=i) \/ (u mod 2=1 /\ h=S i)).
 { destruct (u mod 2) as [|[|w]];[left|right|(clear - Ub h i;lia)];split;try reflexivity;unfold h;symmetry;[apply (Nat.div_unique (S u) 2 i 1)|apply (Nat.div_unique (S u) 2 (S i) 0)];(clear - E i;lia). }
 change (rowPrice d r u) with (valueAt d r u (u/2)) in V. fold i in V.
 pose proof (row_mass_at k j d r u i R ltac:(lia)) as Eu. pose proof (proj1 (kap_small k (S j) K)) as Kp. pose proof (lam_big (S j)) as L. change (2^20)%Z with 1048576%Z in L.
 pose proof (massR_pos k j ltac:(lia)) as Mp. pose proof R as (D & El & Ek & Ep & Em). rewrite Ep in V|-*.
 set (l:=lamT (S j)) in *. set (g:=(muL l^Z.of_nat (i-2)*l^Z.of_nat (i-2))%Z).
 assert (m0:(l<=muL l<=4*l)%Z) by (unfold muL;lia).
 assert (g0:(0<=g)%Z) by (unfold g;apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;(clear - L l m0;lia)).
 assert (T:(tollL (PL k (S (S j)))<=valueAt d r (S u) (h-2))%Z).
 { rewrite <-Ep. apply (lin3i43_cut.toll_at d r (S u) (h-2) (massR k j) D);[rewrite Ep;exact (regPL k _ ltac:((clear - K; lia)))|rewrite El;exact (lamT_ge _)|rewrite El,Ek,Ep;exact (lin3i23_rows.all_constant k (S j) ltac:((clear - K; lia)))|(clear - E Hh L U h i l m0; lia)|exact Em|].
   rewrite El,Ep. fold l. assert (X0:(0<4^Z.of_nat (PL k (S (S j))))%Z) by (apply Z.pow_pos_nonneg;lia).
   destruct Hh as [(M & H)|(M & H)];rewrite H.
   - assert (G:(gainAt l u i=muL l^2*(l^2*g))%Z) by (unfold gainAt,g;replace (u-i) with i by (clear - E H L M U h i l m0; lia);replace (Z.of_nat i) with (2+Z.of_nat (i-2))%Z by (clear - E H L M U h i l m0; lia);rewrite !Z.pow_add_r by (first [clear - E H L M U h i l m0; lia | clear; lia | lia]);ring).
     assert (G2:(gainAt l (S u) (i-2)=l^5*g)%Z) by (unfold gainAt,g;replace (Z.of_nat (S u-(i-2))) with (5+Z.of_nat (i-2))%Z by (clear - E M U i l; lia);rewrite !Z.pow_add_r by (first [clear - i l; lia | clear - l; lia | lia]);ring).
     rewrite G in Eu. rewrite G2. clear G G2. clearbody g. clear - Eu V L Kp Mp X0 g0 m0. revert Eu V L Kp Mp X0 g0 m0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j))))%Z l (kapT k (S j)) (massR k j) (muL l). clear. intros x X l kp N mu Eu V L Kp Mp X0 g0 m0.
     assert (W0:(0<=l*l*(g*N))%Z) by (apply Z.mul_nonneg_nonneg;[nia|apply Z.mul_nonneg_nonneg;lia]).
     assert (Mu:(mu*mu<=16*(l*l))%Z) by nia.
     assert (W:((l-1)*X<=8*(16*(l*l)*(l*l*(g*N))))%Z).
     { apply Z.le_trans with (8*(mu*mu*(l*l*(g*N))))%Z.
       - replace (mu*mu*(l*l*(g*N)))%Z with (mu^2*(l^2*g)*N)%Z by ring. rewrite <-Eu. assert ((l-1)*X<=(l-1)*(8*x))%Z by (apply Z.mul_le_mono_nonneg_l;lia). lia.
       - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;assumption. }
     replace (l^5*g*N)%Z with (l*(l*l*(l*l*(g*N))))%Z by ring. replace (16*(l*X))%Z with (l*(16*X))%Z by ring. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (4096*X<=(l-1)*X)%Z by (apply Z.mul_le_mono_nonneg_r;lia). lia.
   - assert (G:(gainAt l u i=muL l^2*(l^3*g))%Z) by (unfold gainAt,g;replace (Z.of_nat (u-i)) with (3+Z.of_nat (i-2))%Z by (clear - E L M U i l m0; lia);replace (Z.of_nat i) with (2+Z.of_nat (i-2))%Z by (clear - E L M U i l m0; lia);rewrite !Z.pow_add_r by (first [clear - E L M U i l m0; lia | clear; lia | lia]);ring).
     assert (G2:(gainAt l (S u) (S i-2)=muL l*(l^5*g))%Z) by (unfold gainAt,g;replace (Z.of_nat (S u-(S i-2))) with (5+Z.of_nat (i-2))%Z by (clear - E I L M U i l m0; lia);replace (Z.of_nat (S i-2)) with (1+Z.of_nat (i-2))%Z by (clear - E I L M U i l m0; lia);rewrite !Z.pow_add_r by (first [clear - E L M U i l m0; lia | clear; lia | lia]);ring).
     rewrite G in Eu. rewrite G2. clear G G2. clearbody g. clear - Eu V L Kp Mp X0 g0 m0. revert Eu V L Kp Mp X0 g0 m0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j))))%Z l (kapT k (S j)) (massR k j) (muL l). clear. intros x X l kp N mu Eu V L Kp Mp X0 g0 m0.
     assert (W0:(0<=mu*(l*l*l*(g*N)))%Z) by (apply Z.mul_nonneg_nonneg;[lia|];apply Z.mul_nonneg_nonneg;[nia|apply Z.mul_nonneg_nonneg;lia]).
     assert (W:((l-1)*X<=8*(4*l*(mu*(l*l*l*(g*N)))))%Z).
     { apply Z.le_trans with (8*(mu*(mu*(l*l*l*(g*N)))))%Z.
       - replace (mu*(mu*(l*l*l*(g*N))))%Z with (mu^2*(l^3*g)*N)%Z by ring. rewrite <-Eu. assert ((l-1)*X<=(l-1)*(8*x))%Z by (apply Z.mul_le_mono_nonneg_l;lia). lia.
       - apply Z.mul_le_mono_nonneg_l;[(clear;lia)|]. apply Z.mul_le_mono_nonneg_r;[exact W0|lia]. }
     replace (mu*(l^5*g)*N)%Z with (l*(l*(mu*(l*l*l*(g*N)))))%Z by ring. replace (16*(l*X))%Z with (l*(16*X))%Z by ring. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (4096*X<=(l-1)*X)%Z by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 assert (Hu:h<=S u) by (unfold h;apply Nat.Div0.div_le_upper_bound;lia).
 split.
 - change (rowPrice d r (S u)) with (valueAt d r (S u) h). rewrite <-Ep. refine (Z.le_trans _ _ _ (eq_ind_r (fun p=>_ p<=_)%Z T Ep) _). apply mark_order;try (first [clear - E Hh Hu L U h i l m0; lia | clear; lia | clear - E Hh L U h i l m0; lia | clear - Hu h; lia | lia]);[exact D|]. unfold capital. rewrite Em. lia.
 - fold h. pose proof (lin3exv_dates.toll_ratio' k j K) as TR.
   destruct (lin3e663_drift.reached_bar d r (S u) (h-2) ltac:(fold h;(clear - E Hh L U h i l m0;lia)) ltac:(rewrite Ep;(clear - E L T TR U h i l m0;lia))) as [_ B]. clear - B E Hh L U h i l m0;lia.
Qed.
Lemma ap_two k j : 6<=k -> j+4<=k -> (2*top k j<=AP (dP (rD k j)))%Z.
Proof. intros K J. pose proof (proj1 (lin3xi2_gone.ap_room k j _ _ K (lin3xu0_row.row_is k j K J))) as A. unfold top. pose proof (Z.pow_nonneg 4 (Z.of_nat (dP (rD k j))) ltac:(lia)). lia. Qed.
Theorem zero_low k j : 6<=k -> j+4<=k -> 24<=lin3e671_law.rootDate k -> (forall i,j=S i -> 13<=rU k i) -> (valueAt (rD k j) (rR k j) (rM k j-1) 0<=AP (dP (rD k j)))%Z.
Proof.
 intros K J Cb H. pose proof (ap_two k j K J) as A. refine (Z.le_trans _ _ _ _ A). unfold top. pose proof (lin3xu0_row.row_is k j K J) as R. destruct j as [|i].
 - change (rM k 0) with (S (lin3e668_law.finalCall (lin3e671_law.rootDate k))). replace (S (lin3e668_law.finalCall (lin3e671_law.rootDate k))-1) with (lin3e668_law.finalCall (lin3e671_law.rootDate k)) by (clear;lia).
   exact (lin3exv_dates.ordinary_root k _ _ K R ltac:(lia)).
 - specialize (H i eq_refl). change (rM k (S i)) with (lin3e565_tail.thirdLength (rU k i)). replace (rU k i) with (S (rU k i-1)) by lia.
   refine (lin3exv_dates.ordinary_row k i _ _ _ _ (rU k i-1) K (lin3xu0_row.row_is k i K ltac:(lia)) R ltac:(lia) _). exact (before_ceiling k i (rU k i-1) K ltac:(lia)).
Qed.
Theorem fact_of k j : 6<=k -> j+4<=k -> 24<=lin3e671_law.rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 row_low k j \/ row_miss k j \/ row_edge k j \/ row_high2 k j \/ row_high0 k j \/ (13<=rU k j /\ Fact k j (kindOf k j)).
Proof.
 intros K J Cb H. pose proof (zero_low k j K J Cb H) as Z0. unfold row_low,row_miss,row_edge,row_high2,row_high0.
 destruct (lin3xu0_row.date_stop k j K) as (Le & _ & _).
 destruct (Nat.lt_ge_cases (rU k j) 13) as [?|G13];[tauto|]. unfold kindOf.
 destruct (Nat.eqb_spec (rU k j) (rM k j)) as [E|N];[do 5 right;split;[exact G13|exact E]|]. assert (Lt:rU k j<rM k j) by lia.
 destruct (Z.leb_spec (rowToll k j) (price k j)) as [T|T];[do 5 right;split;[exact G13|exact (conj Lt T)]|].
 destruct (Z_lt_ge_dec (AP (dP (rD k j))) (price k j)) as [A|A];[tauto|]. assert (Cap:(price k j<=AP (dP (rD k j)))%Z) by lia.
 destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [Ed|Ed];[tauto|]. assert (Jm:S (rU k j)<rM k j) by lia.
 pose proof (past_ceiling k j K J Lt) as V. destruct (next_paid k j _ _ (rU k j) K (lin3xu0_row.row_is k j K J) ltac:(lia) V) as (Pd & Ma).
 assert (Mb:0<wideMarker (rD k j) (rR k j) (rM k j-1)) by (exact (saved_pos k j (rM k j-1) K J ltac:(lia) Z0)).
 destruct (Nat.odd (rU k j)) eqn:O.
 - assert (Od:rU k j mod 2=1) by (apply Nat.odd_spec in O;destruct O as (a & Ea);symmetry;apply (Nat.mod_unique _ 2 a 1);lia).
   do 5 right. split;[exact G13|]. split;[exact (lin3ya2_lean.row_ready k j K J ltac:(lia) Lt)|]. exact (conj Od (conj Jm (conj Cap (conj T (conj Pd (conj Ma Mb)))))).
 - assert (Ev:rU k j mod 2=0) by (rewrite <-Nat.negb_even in O;apply Bool.negb_false_iff in O;apply Nat.even_spec in O;destruct O as (a & Ea);symmetry;apply (Nat.mod_unique _ 2 a 0);lia).
   assert (Er:lin3xu0_walk.evenRow (rD k j) (rR k j) (rU k j) (rM k j)) by exact (conj Ev (conj Jm (conj (Nat.le_trans 12 13 _ ltac:(lia) G13) (conj Cap (conj T (conj Pd (conj Ma Mb))))))).
   destruct (Nat.eqb_spec (rU k j mod 4) 2) as [M|M].
   + destruct (Z_lt_ge_dec (352*top k j) (15*lin3e772_index.chargeAt (dP (rD k j)) (price k j))) as [B|B];[tauto|].
     do 5 right. split;[exact G13|]. assert (Ch:(15*lin3e772_index.chargeAt (dP (rD k j)) (rowPrice (rD k j) (rR k j) (rU k j))<=352*4^Z.of_nat (dP (rD k j)))%Z) by (unfold top,price in B;lia).
     exact (conj Er (conj M Ch)).
   + assert (M0:rU k j mod 4=0) by (pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 4 ltac:(lia));lia).
     destruct (Z_lt_ge_dec (11*top k j) (2*price k j)) as [B|B];[tauto|]. do 5 right. split;[exact G13|].
     pose proof (tops _ (lin3xu0_row.row_wide k j K J)) as T4. unfold top,price in B.
     assert (C5:(2*rowPrice (rD k j) (rR k j) (rU k j)<=11*4^Z.of_nat (dP (rD k j)))%Z) by lia. refine (conj Er (conj M0 (conj C5 _))). unfold lin3e772_index.chargeAt. lia.
Qed.
End lin3xv6_kind.

Module lin3xv6_link.
(* The tape side of the rows, from the kinds alone. link_of : a row whose kind is a fact is one link, from any front; its deadline is raised by one (b)
   when the row below it carries. *)
(* A paid row whose deadline was raised, with marker 0 gone at the added date and fewer than two markers to spare. *)
Import lin3e41_tow lin3e9_unit lin3e20_zone lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3xu0_state lin3xv6_kind.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FV := lin3f27_link.FV.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Definition gone_tall (k j:nat) : Prop := (AP (dP (rD k j))<valueAt (rD k j) (rR k j) (rM k j) 0)%Z /\ rU k j/2<wideMarker (rD k j) (rR k j) (rU k j)+2.
(* What is asked of a row: its date is not small, its kind is a fact, marker 0 is saved at the last date. *)
Definition Good (k j:nat) : Prop := 13<=rU k j /\ Fact k j (kindOf k j) /\ (valueAt (rD k j) (rR k j) (rM k j-1) 0<=AP (dP (rD k j)))%Z.
Lemma rok j : lin3f10_guard.rOK (10+Z.of_nat j) /\ lin3f10_guard.rOK (10+Z.of_nat j+1). Proof. unfold lin3f10_guard.rOK. lia. Qed.
Lemma slot_here k j : 9<=rU k j -> lin3w12_level.slotOf (Z.of_nat (rU k j))<=3 /\ rU k j=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength (rU k j))+lin3w12_level.slotOf (Z.of_nat (rU k j)).
Proof. exact (lin3w12_level.slot_at (rU k j) (Z.of_nat (rU k j)) eq_refl). Qed.
Theorem link_paid k j b f : 6<=k -> j+4<=k -> 13<=rU k j -> rU k j<rM k j -> (tollL (dP (rD k j))<=rowPrice (rD k j) (rR k j) (rU k j))%Z ->
 (valueAt (rD k j) (rR k j) (rM k j-1) 0<=AP (dP (rD k j)))%Z -> (b=true -> raisedOK k j /\ ~gone_tall k j /\ f<>FV) ->
 linkAt (10+Z.of_nat j)%Z (rowV k j b Paid) (f,3) (nextS f (Z.of_nat (rU k j)) Paid,3).
Proof.
 intros K J U13 Lt Pd Z0 Rs. destruct (rok j) as (R0 & R1). destruct (slot_here k j ltac:(lia)) as (Sl & Es). unfold rowV,lim,nextS. cbv zeta. destruct b.
 - destruct (Rs eq_refl) as ([Sv|Gn] & Ng & Nf).
   + apply (lin3xu0_walk.tall_row k j (S (rM k j)) K J Lt ltac:(lia) Pd _ _ Sl Es _ f);[|exact R0|exact R1]. replace (S (rM k j)-1) with (rM k j) by lia. exact Sv.
   + assert (Ma:wideMarker (rD k j) (rR k j) (rU k j)+2<=rU k j/2).
     { destruct (Nat.le_gt_cases (wideMarker (rD k j) (rR k j) (rU k j)+2) (rU k j/2)) as [H|H];[exact H|]. exfalso. apply Ng. exact (conj (proj1 Gn) H). }
     exact (lin3xu0_walk.gone_row k j K J Lt (rM k j) _ _ _ f Lt Pd (lin3ya2_lean.row_clear k j (rU k j) K J ltac:(lia) (le_n _)) Sl Es Ma (saved_pos k j (rM k j-1) K J ltac:(lia) Z0) Gn Nf R0 R1).
 - exact (lin3xu0_walk.tall_row k j (rM k j) K J Lt Lt Pd _ _ Sl Es _ f Z0 R0 R1).
Qed.
Theorem link_of k j b f : 6<=k -> j+4<=k -> Good k j -> (b=true -> kindOf k j=Paid /\ raisedOK k j /\ ~gone_tall k j /\ f<>FV) ->
 linkAt (10+Z.of_nat j)%Z (rowV k j b (kindOf k j)) (f,3) (nextS f (Z.of_nat (rU k j)) (kindOf k j),3).
Proof.
 intros K J (U13 & F & Z0) Rs. destruct (rok j) as (R0 & R1).
 assert (B0:kindOf k j<>Paid -> b=false) by (intro N;destruct b;[exfalso;exact (N (proj1 (Rs eq_refl)))|reflexivity]).
 destruct (kindOf k j) eqn:Ek.
 - destruct F as (Lt & Pd). exact (link_paid k j b f K J U13 Lt Pd Z0 (fun E=>proj2 (Rs E))).
 - rewrite (B0 ltac:(discriminate)). destruct F as (Lt & Pd). exact (link_paid k j false f K J U13 Lt Pd Z0 ltac:(discriminate)).
 - rewrite (B0 ltac:(discriminate)). destruct (slot_here k j ltac:(lia)) as (Sl & Es). unfold rowV,lim,nextS. cbv zeta. cbn [Fact] in F. cbv zeta in F.
   apply lin3xt0_tall.free_link. pose proof (lin3xu0_state.tie_row k j _ f _ _ K J F Sl Es R0 R1) as G. destruct f;exact G.
 - rewrite (B0 ltac:(discriminate)). destruct F as (G & O). unfold rowV,lim,nextS. cbv zeta. rewrite <-(lin3xe2_num.odd_front _ _ (eq_refl (Z.of_nat (rU k j)))).
   apply lin3xt0_tall.free_link. exact (lin3xe2_row.low_free _ _ _ _ _ G O _ f R0 R1).
 - rewrite (B0 ltac:(discriminate)). destruct F as (O & M4 & Ch). assert (Lt:rU k j<rM k j) by (destruct O as (_ & Jm & _);lia). unfold rowV,lim,nextS. cbv zeta. apply lin3xt0_tall.free_link.
   exact (lin3xu0_walk.spent_row k j (rM k j) K J Lt O (lin3ya2_lean.row_clear k j (S (rU k j)) K J ltac:(lia) ltac:(lia)) _ f M4 R0 R1).
 - rewrite (B0 ltac:(discriminate)). destruct F as (O & M4 & C5 & Ch). assert (Lt:rU k j<rM k j) by (destruct O as (_ & Jm & _);lia). unfold rowV,lim,nextS. cbv zeta. apply lin3xt0_tall.free_link.
   exact (lin3xu0_walk.bare_row k j (rM k j) K J Lt O (lin3ya2_lean.row_clear k j (S (rU k j)) K J ltac:(lia) ltac:(lia)) _ f M4 C5 R0 R1).
Qed.
End lin3xv6_link.

Module lin3yb1_paid.
(* A row of any mass W (the line's rows have mass massR / 16336): an unpaid row whose price has passed an eighth of its top pays its toll one date later,
   with two markers to spare. *)
Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper
 lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e570_row lin3e573_order lin3e659_bound lin3e9_unit lin3w11_mass lin3w11_rows
 lin3exv_law lin3exv_rows lin3exv_edge lin3xu0_state.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Opaque lamT kapT tollL lin3e671_law.rootDate AP.
Theorem next_paidW k j d r W u : 7<=k -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) -> vL (lamT (S j)) (kapT k (S j)) r=W -> (0<W)%Z -> 5<=u -> (4^Z.of_nat (dP d)<=8*rowPrice d r u)%Z ->
 (tollL (dP d)<=rowPrice d r (S u))%Z /\ wideMarker d r (S u)+2<=S u/2 /\ exists jT,jT+1<=S u/2 /\ (tollL (dP d)<=valueAt d r (S u) jT)%Z.
Proof.
 intros K D El Ek Ep Em0 Mp U V. pose proof (Nat.div_mod u 2 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as Ub. set (i:=u/2) in *.
 assert (I:2<=i) by lia. set (h:=S u/2).
 assert (Hh:(u mod 2=0 /\ h=i) \/ (u mod 2=1 /\ h=S i)).
 { destruct (u mod 2) as [|[|w]];[left|right|(clear - Ub h i;lia)];split;try reflexivity;unfold h;symmetry;[apply (Nat.div_unique (S u) 2 i 1)|apply (Nat.div_unique (S u) 2 (S i) 0)];(clear - E i;lia). }
 change (rowPrice d r u) with (valueAt d r u (u/2)) in V. fold i in V.
 assert (Eu:((lamT (S j)-1)*valueAt d r u i+kapT k (S j)=gainAt (lamT (S j)) u i*W)%Z) by (pose proof (lin3i43_cut.mass_at d r u i D ltac:(lia)) as V0;rewrite El,Ek,Em0 in V0;exact V0). pose proof (proj1 (kap_small k (S j) (PeanoNat.Nat.lt_le_incl _ _ K))) as Kp. pose proof (lam_big (S j)) as L. change (2^20)%Z with 1048576%Z in L.
 assert (Em:vL (dlam d) (dkap d) r=W) by (rewrite El,Ek;exact Em0). rewrite Ep in V|-*.
 set (l:=lamT (S j)) in *. set (g:=(muL l^Z.of_nat (i-2)*l^Z.of_nat (i-2))%Z).
 assert (m0:(l<=muL l<=4*l)%Z) by (unfold muL;lia).
 assert (g0:(0<=g)%Z) by (unfold g;apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;(clear - L l m0;lia)).
 assert (T:(tollL (PL k (S (S j)))<=valueAt d r (S u) (h-2))%Z).
 { rewrite <-Ep. apply (lin3i43_cut.toll_at d r (S u) (h-2) W D);[rewrite Ep;exact (regPL k _ ltac:((clear - K; lia)))|rewrite El;exact (lamT_ge _)|rewrite El,Ek,Ep;exact (lin3i23_rows.all_constant k (S j) ltac:((clear - K; lia)))|(clear - E Hh L U h i l m0; lia)|exact Em|].
   rewrite El,Ep. fold l. assert (X0:(0<4^Z.of_nat (PL k (S (S j))))%Z) by (apply Z.pow_pos_nonneg;(clear;lia)).
   destruct Hh as [(M & H)|(M & H)];rewrite H.
   - assert (G:(gainAt l u i=muL l^2*(l^2*g))%Z) by (unfold gainAt,g;replace (u-i) with i by (clear - E H L M U h i l m0; lia);replace (Z.of_nat i) with (2+Z.of_nat (i-2))%Z by (clear - E H L M U h i l m0; lia);rewrite !Z.pow_add_r by (first [clear - E H L M U h i l m0; lia | clear; lia | lia]);ring).
     assert (G2:(gainAt l (S u) (i-2)=l^5*g)%Z) by (unfold gainAt,g;replace (Z.of_nat (S u-(i-2))) with (5+Z.of_nat (i-2))%Z by (clear - E H L M U h i l m0; lia);rewrite !Z.pow_add_r by (first [clear - L i l m0; lia | clear; lia | lia]);ring).
     rewrite G in Eu. rewrite G2. clear G G2. clearbody g. clear - Eu V L Kp Mp X0 g0 m0. revert Eu V L Kp Mp X0 g0 m0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j))))%Z l (kapT k (S j)) W (muL l). clear. intros x X l kp N mu Eu V L Kp Mp X0 g0 m0.
     assert (W0:(0<=l*l*(g*N))%Z) by (apply Z.mul_nonneg_nonneg;[nia|apply Z.mul_nonneg_nonneg;lia]).
     assert (Mu:(mu*mu<=16*(l*l))%Z) by nia.
     assert (W:((l-1)*X<=8*(16*(l*l)*(l*l*(g*N))))%Z).
     { apply Z.le_trans with (8*(mu*mu*(l*l*(g*N))))%Z.
       - replace (mu*mu*(l*l*(g*N)))%Z with (mu^2*(l^2*g)*N)%Z by ring. rewrite <-Eu. assert ((l-1)*X<=(l-1)*(8*x))%Z by (apply Z.mul_le_mono_nonneg_l;lia). lia.
       - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;assumption. }
     replace (l^5*g*N)%Z with (l*(l*l*(l*l*(g*N))))%Z by ring. replace (16*(l*X))%Z with (l*(16*X))%Z by ring. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (4096*X<=(l-1)*X)%Z by (apply Z.mul_le_mono_nonneg_r;lia). lia.
   - assert (G:(gainAt l u i=muL l^2*(l^3*g))%Z) by (unfold gainAt,g;replace (Z.of_nat (u-i)) with (3+Z.of_nat (i-2))%Z by (clear - E L M U i l m0; lia);replace (Z.of_nat i) with (2+Z.of_nat (i-2))%Z by (clear - E L M U i l m0; lia);rewrite !Z.pow_add_r by (first [clear - E L M U i l m0; lia | clear; lia | lia]);ring).
     assert (G2:(gainAt l (S u) (S i-2)=muL l*(l^5*g))%Z) by (unfold gainAt,g;replace (Z.of_nat (S u-(S i-2))) with (5+Z.of_nat (i-2))%Z by (clear - E I L M U i l m0; lia);replace (Z.of_nat (S i-2)) with (1+Z.of_nat (i-2))%Z by (clear - E I L M U i l m0; lia);rewrite !Z.pow_add_r by (first [clear - E L M U i l m0; lia | clear; lia | lia]);ring).
     rewrite G in Eu. rewrite G2. clear G G2. clearbody g. clear - Eu V L Kp Mp X0 g0 m0. revert Eu V L Kp Mp X0 g0 m0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j))))%Z l (kapT k (S j)) W (muL l). clear. intros x X l kp N mu Eu V L Kp Mp X0 g0 m0.
     assert (W0:(0<=mu*(l*l*l*(g*N)))%Z) by (apply Z.mul_nonneg_nonneg;[lia|];apply Z.mul_nonneg_nonneg;[nia|apply Z.mul_nonneg_nonneg;lia]).
     assert (W:((l-1)*X<=8*(4*l*(mu*(l*l*l*(g*N)))))%Z).
     { apply Z.le_trans with (8*(mu*(mu*(l*l*l*(g*N)))))%Z.
       - replace (mu*(mu*(l*l*l*(g*N))))%Z with (mu^2*(l^3*g)*N)%Z by ring. rewrite <-Eu. assert ((l-1)*X<=(l-1)*(8*x))%Z by (apply Z.mul_le_mono_nonneg_l;lia). lia.
       - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;[exact W0|lia]. }
     replace (mu*(l^5*g)*N)%Z with (l*(l*(mu*(l*l*l*(g*N)))))%Z by ring. replace (16*(l*X))%Z with (l*(16*X))%Z by ring. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (4096*X<=(l-1)*X)%Z by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 assert (Hu:h<=S u) by (unfold h;apply Nat.Div0.div_le_upper_bound;(clear - U;lia)).
 split;[|split].
 - change (rowPrice d r (S u)) with (valueAt d r (S u) h). rewrite <-Ep. refine (Z.le_trans _ _ _ (eq_ind_r (fun p=>_ p<=_)%Z T Ep) _). apply mark_order;try (first [clear - E Hh Hu L U h i l m0; lia | clear; lia | clear - E Hh L U h i l m0; lia | clear - Hu h; lia | lia]);[exact D|]. unfold capital. rewrite Em. lia.
 - fold h. pose proof (lin3exv_dates.toll_ratio' k j (PeanoNat.Nat.lt_le_incl _ _ K)) as TR.
   destruct (lin3e663_drift.reached_bar d r (S u) (h-2) ltac:(fold h;(clear - E Hh L U h i l m0;lia)) ltac:(rewrite Ep;(clear - E L T TR U h i l m0;lia))) as [_ B]. clear - B E Hh L U h i l m0;lia.
 - exists (h-2). split;[fold h;(clear - E Hh L U h i l m0;lia)|exact T].
Qed.
End lin3yb1_paid.
