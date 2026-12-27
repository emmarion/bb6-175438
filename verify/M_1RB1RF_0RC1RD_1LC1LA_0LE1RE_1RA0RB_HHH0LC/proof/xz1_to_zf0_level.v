(* 5 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e246_to_i25_sizes
 e259_to_i38_budget e267_to_e581_range e27_to_e38_up e305_to_e311_small e307_to_xi2_seed e30_to_e40_chk e318_to_e675_turn e343_to_e695_law
 e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e445_to_i49_final e448_to_f23_slots e491_to_e706_join e522_to_e566_weight e565_to_exv_law
 e645_to_x17_dig e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e697_to_h22_four e714_to_x04_gap
 e725_space_to_space e732_to_v12_mid e736_to_x05_slot e756_to_i22_rear e764_to_xy4_read e772_to_xu8_three e774_to_xf2_cut e774_to_xu8_good
 e774_to_xy4_slot2 e775_law_to_law e775_to_xu2_fall e786_to_v10_fold e83_to_e89_tokj ex1_to_ya1_cond ex7_to_ya4_car2 exk_to_ya6_k3 exv_to_exv_rows
 exv_to_yb1_paid f17_to_h93_rows h68_to_x12_v_i40_rows i12_to_w12_guards v18_to_w43_level v18_to_xf4_cut w12_to_w14_rootg w22_to_xh1_guard
 w27_to_xt0_tall xd0_to_zg_restnum xe2_to_xs4_rows xi2_to_xt2_prod xs7_to_xw4_visit xv4_to_ya4_high0 xv5_to_ya6_two xv7_to_ya6_class xw1_to_xx7_cover
 xw5_to_ya5_stops xw8b_to_yb1_rest3 xw9_eight_to_top xx7_to_xy4_state xy4_to_xz4_num xy4_to_ze1_read xy4_to_zh5_dates xz0_to_ze2_plain
 xz1_saved_to_strip xz1_to_xz1_band xz1_to_xz1_near xz1_to_xz4_law xz3_adic_to_inst xz3_to_xz3_rowcov ya6_one_to_three.
From L3 Require lin3xz9_gate.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation AP := lin3e9_unit.AP.
Local Notation afterPasses := lin3e766_roll.afterPasses.

Module lin3xz1_rows.
(* The one-short rows of the ladder, date rU k j, deadline rM k j = S (rU k j), 1 <= j, j + 5 <= k, k >= 7.
     row_prem   : they fulfil lin3xz1_near.nearPrem;   edge_state : a slot read by both registers, with its visit, is a state of lin3xz1_state (exit edgeF f f1; f when the deadline is raised);
     edge_any   : a state, or the carrying row (date 0 mod 4, 15 A <= 352 X; lin3xz9_law.carry_one). *)
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean
 lin3ya6_lcover lin3xx7_cover lin3xz1_state.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation tm := lin3r_rules.tm.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Section Row.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J5 : j+5<=k.
Hypothesis J1 : 1<=j.
Hypothesis Jm : S (rU k j)=rM k j.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Local Notation Early := (forall a,1<=a<u -> lin3e722_price.earlyPrice P (rowPrice d r a)).
Lemma date49 : 49<=u. Proof. exact (lin3xy4_law.floor_of k j K J5). Qed.
Lemma ready1 : lin3e729_row.readyRow d r (S j) u (S u).
Proof. rewrite Jm. exact (lin3xu0_row.row_ready k j K J). Qed.
Lemma over1 : (dM d<y)%Z.
Proof. destruct (lin3xu0_row.date_stop k j K) as (_ & [E|E] & _);[lia|exact E]. Qed.
Lemma clear1 : lin3f56_lean.clearOK d r (S u). Proof. exact (lin3xy4_law.clear_of k j K J5 (S u) ltac:(lia)). Qed.
Lemma early1 : Early. Proof. intros a A. exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A). Qed.
Lemma kap1 : (0<=dkap d)%Z. Proof. rewrite (lin3xu0_row.row_kap k j K J). exact (lin3e305_room.kap_all k (S j) ltac:(lia)). Qed.
Lemma positive1 : (0<=y)%Z. Proof. pose proof (past_ceiling k j K J ltac:(lia)) as A. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia). unfold top in A. lia. Qed.
Lemma digit1 : (y mod lin3e9_inv.mZ (dh d)=dc d)%Z.
Proof. destruct (lin3xu0_row.row_ready k j K J ltac:(lia)) as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)). Qed.
Theorem row_train : (15*chargeAt P y<=352*X)%Z -> lin3e774_inside.trainPrice d y.
Proof.
 intro Ch. pose proof positive1 as Po. pose proof digit1 as Dg. split;[exact Po|]. split;[exact Ch|]. clear Ch. revert Po Dg. unfold price.
 destruct j as [|[|i]];[exfalso;lia| |].
 - intros Po Dg. change (rD k 1) with (lin3e41_fin.d4K k 0 0 0) in *.
   assert (H1:dh (lin3e41_fin.d4K k 0 0 0)=k+9) by reflexivity. assert (H2:dc (lin3e41_fin.d4K k 0 0 0)=lin3e40_w4.c4h k) by reflexivity. rewrite H1,H2 in Dg.
   exact (lin3e774_third.third_good k _ ltac:(clear -K;lia) Dg).
 - intros Po Dg Mi. destruct (lin3e645_wide.all_width k i K ltac:(lia)) as (W3 & W4). unfold lin3e581_range.childH in W3,W4.
   exact (lin3xu8_good.profile_good k i _ ltac:(lia) ltac:(lia) ltac:(lia) Dg Mi).
Qed.
(* the date premise of lin3xz6_cell.cell_apart, at the date u - 2 of the fee *)
Lemma fee_far : u mod 4=0 -> (Z.of_nat k+Z.of_nat j+6<=2^Z.of_nat (S j)*Z.of_nat (S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u))-S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u))/2))%Z.
Proof.
 intro M4. pose proof date49 as U49. pose proof (lin3xi2_spent.date40 _ M4 ltac:(lia)) as Ph. set (t:=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)) in *.
 pose proof (lin3xw7_ready.floor52_6 k j K J5) as F.
 assert (D1:22*4^(k-5-j)<=S t-S t/2) by (pose proof (Nat.pow_nonzero 4 (k-5-j) ltac:(discriminate));pose proof (Nat.div_mod_eq (S t) 2);lia).
 set (a:=k-5-j) in *.
 assert (E1:(Z.of_nat j+1<=2^Z.of_nat j)%Z) by (pose proof (Z.pow_gt_lin_r 2 (Z.of_nat j) ltac:(lia) ltac:(lia));lia).
 assert (E2:a+1<=4^a) by (pose proof (Nat.pow_gt_lin_r 4 a ltac:(lia));lia). assert (Ek:k=a+5+j) by lia.
 eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact (proj1 (Nat2Z.inj_le _ _) D1)]].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (E3:(1*Z.of_nat (4^a)<=2^Z.of_nat j*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (E4:(2^Z.of_nat j*1<=2^Z.of_nat j*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
Theorem row_prem : lin3xz1_near.nearPrem d r u (S j) (lin3xz3_adic.floorR k j) (lin3xz4_num.fr k j).
Proof.
 pose proof date49 as U49. split;[exact (lin3xu0_row.row_reg k j K J)|exact (lin3xu0_row.row_plain k j K J)|exact kap1|exact ready1|lia|rewrite Jm;exact (lin3xu0_row.date_stop k j K)|exact early1|exact clear1|exact (lin3xw4_row.row_scale k j K J)
  |exact (lin3xw4_res.row_windowed k j y K J digit1)| |exact (lin3xz4_num.row_under k j K J5)|exact (lin3xz4_num.row_floor k j K J5)|exact row_train|].
 - split.
   { unfold lin3xz3_adic.floorR. clear. destruct j as [|[|z]];[change (k+7<8*(k+0)+80)|change (k+9<8*(k+1)+80)|change (lin3e270_range.span k (lin3e584_row.rowIndex z)<8*(k+S (S z))+80);unfold lin3e270_range.span,lin3e584_row.rowIndex];lia. }
   refine (lin3xz3_adic.row_adicAt2 k j K J d r u (proj1 (lin3xu0_row.row_is k j K J)) (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_kap k j K J) (lin3xu0_row.row_size k j K J) _).
   replace (Z.of_nat (k+j+11)) with (Z.of_nat k+Z.of_nat j+11)%Z by (clear;lia). exact (lin3xz4_num.date_far k j K J5).
 - intro E. pose proof (lin3xz6_cell.band _ _ _ _ E) as (Lo & Hi). pose proof E as (_ & _ & _ & _ & _ & M4 & _).
   exact (lin3xz6_cell.cell_apart k j d r u (S j) K J (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_kap k j K J) (lin3xu0_row.row_size k j K J) (lin3xz6_cell.cell_one _ _ _ _ E) (fee_far M4) Lo Hi).
Qed.
Lemma digits1 : lin3e716_turn.digitOK d r (S u). Proof. exact (lin3xz1_near.near_digits _ _ _ _ _ _ row_prem). Qed.
(* One state from a slot *)
Theorem edge_state c Sl f f1 : (y<tollL P)%Z ->
 (forall A R U z c0,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S u) A -> Child k j c R U -> A R u z c0 -> lin3e729_caller.returnedRow d r u z [] ->
  exists dst,c0 -[tm]->* dst /\ A (afterPasses d r (S u) (u/2) (S u) (Sl U)) (S u) [] dst) ->
 lin3e725_tag.pricesFit d r (S u) (u/2) -> (u mod 4=3 -> f=F1) -> lin3xz1_near.nearReads P Sl f f1 -> (c=true -> lin3xu0_state.raisedOK k (S j) /\ f<>FV /\ f1<>FV) ->
 AnyF k j c (fun b T=>afterPasses d r (S u) (u/2) (lin3xu0_state.lim k j b) (Sl T)) (fun b fr=>if b then f else lin3xz1_walk.edgeF f f1 fr).
Proof.
 intros Tl Vs Tg E3 Rd C. pose proof date49 as U49. destruct (lin3xv6_link.rok j) as (R0 & R0').
 unfold AnyF. cbv zeta. split;[lia|]. split;[lia|]. split.
 { intros A R U z c0 Fl Wv Ch St Rt. cbn [lin3xu0_state.lim]. rewrite <-Jm in Wv|-*. exact (Vs A R U z c0 Fl Wv Ch St Rt). }
 split;[intro T;exact (lin3xy4_raise.raise_tail k j K J ltac:(lia) (Sl T) Tl)|]. split.
 { intros b fr lo hi Rs Lo Hi. destruct (lin3xz1_near.near_walk _ _ _ _ _ _ row_prem Sl f f1 _ fr lo hi Tg Rd R0 R0' Lo) as (Zr & Rz). destruct b;cbn [lin3xu0_state.lim] in *;rewrite <-Jm in Hi|-*;[|exact (Zr Hi)].
   destruct (Rs eq_refl) as (Ok & Nf). refine (Rz _ Nf Hi). unfold lin3xu0_state.raisedOK in Ok. cbv zeta in Ok. rewrite <-Jm in Ok. destruct Ok as [Sv|Sp];[left;exact (saved_pos k j (S u) K J ltac:(lia) Sv)|right;exact Sp]. }
 split;[intro E;destruct (C E) as (C1 & C2 & C3);split;[exact C1|];intros [|] [| |];assumption|]. split;[intros E;exfalso;lia|].
 intros M b f0 Nf. rewrite (E3 M). destruct b;[reflexivity|]. destruct f0;try reflexivity. exfalso. exact (Nf eq_refl).
Qed.
Theorem slot_state Sl f f1 : (y<tollL P)%Z -> lin3xz1_near.nearSlot d r u Sl f f1 -> AnyF k j false (fun b T=>afterPasses d r (S u) (u/2) (lin3xu0_state.lim k j b) (Sl T)) (fun b fr=>if b then f else lin3xz1_walk.edgeF f f1 fr).
Proof.
 intros Tl (Vs & Tg & E3 & Rd). apply (edge_state false Sl f f1 Tl);[|exact Tg|exact E3|exact Rd|discriminate]. intros A R U z c0 Fl Wv Ch St Rt. cbn [Child] in Ch. subst U. exact (Vs A R z c0 Fl Wv St Rt).
Qed.
(* A one-short unpaid row: a state, or the carrying row *)
Theorem edge_any : (price k j<rowToll k j)%Z -> (exists Bd nx,AnyF k j false Bd nx) \/ (y<=AP P)%Z /\ u mod 4=0 /\ (15*chargeAt P y<=352*X)%Z.
Proof. intro Tl. destruct (lin3xz1_near.near_row _ _ _ _ _ _ row_prem Tl) as [(S0 & f & f1 & N)|C];[left;do 2 eexists;exact (slot_state S0 f f1 Tl N)|right;exact C]. Qed.
End Row.
End lin3xz1_rows.

Module lin3xz9_law.
(* The carry row one before the deadline, for the rows rD k j (pinch, fold, child), 1 <= j, j + 5 <= k, as a state lin3xz1_state.AnyF.
     carry_one : date 0 mod 4, date + 1 = deadline, 15 A <= 352 X  ->  AnyF k j true carryBody carryNx;   carryNx: exit FE, but F1 from F1 when the deadline is not raised.
   Its readings are lin3xz1_near.carry_read, its visit lin3xz6_carry.carry_visit1;  the cell is in lin3xz1_near. *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state.
Local Notation rU := lin3xu0_row.rU.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation AnyF := lin3xz1_state.AnyF.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Opaque lin3e570_row.rowPrice lin3e570_slots.feeAt tollL lin3e671_law.rootDate lin3e729_caller.returnFields lin3e659_bound.wideMarker
 lin3e573_order.valueAt lin3e766_roll.afterPasses.
Definition carryNx (b:bool) (f:lin3f27_link.front) : lin3f27_link.front := if b then FE else lin3xz1_walk.edgeF FE F1 f.
Definition slotGap k j : N := lin3e768_pass.backGap (dP (rD k j)) (rowPrice (rD k j) (rR k j) (rU k j)) (lin3e570_slots.feeAt (rD k j) (rR k j) (thirdDate (thirdLength (rU k j)))).
Definition carryBody k j (b:bool) (T:list run) : list run := afterPasses (rD k j) (rR k j) (S (rU k j)) (rU k j/2) (lim k j b) (trailRuns [slotGap k j] T).
Theorem carry_one k j : 8<=k -> j+5<=k -> 1<=j -> lin3xz9_gate.edgeWide k j -> (rowPrice (rD k j) (rR k j) (rU k j)<=AP (dP (rD k j)))%Z -> AnyF k j true (carryBody k j) carryNx.
Proof.
 intros K8 J5 J1 W Cap. assert (K:7<=k) by lia. pose proof W as (M4 & Ed & X12 & Ch). pose proof (lin3xz1_rows.row_prem k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 J1 Ed) as H.
 pose proof (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia))) as Tl. pose proof (lin3xz1_near.low_plain _ _ _ _ _ _ H Tl Cap) as Pn.
 assert (E:level (k-4)=k) by (unfold level;lia). pose proof (lin3xz9_gate.gates (k-4) j) as G. pose proof (lin3xz9_gate.wide_raises (k-4) j) as Wr. unfold lin3xz9_gate.gatesAt in G. rewrite E in G,Wr. destruct (G (PeanoNat.Nat.lt_le_incl _ _ K) J5 W J1) as (Tp & Sl & Rm & Snt & Sz).
 apply (lin3xz1_rows.edge_state k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 J1 Ed true (fun T=>trailRuns [slotGap k j] T) FE F1 Tl).
 - intros A R U z c0 Fl Wv Cd St Rt. cbn [lin3xz1_state.Child] in Cd. rewrite <-Snt,Sz in Cd. exact (lin3xz6_carry.carry_visit1 _ _ _ (S j) Pn M4 A R U z c0 (lin3xz1_near.near_over _ _ _ _ _ _ H) Tp Sl Rm Cd Fl Wv St Rt).
 - exact (lin3xz1_plain.tags_half _ _ _ _ Pn).
 - intro M3. exfalso. lia.
 - exact (lin3xz1_near.carry_read _ _ _ _ _ _ H Tl Cap M4 Ch).
 - intros _. split;[exact (Wr (PeanoNat.Nat.lt_le_incl _ _ K) J5 W ltac:(lia))|]. split;discriminate.
Qed.
End lin3xz9_law.

Module lin3ya6_level6.
(* Every root of a pinch or fold level has a law.
   occ_three_again : C = 3 mod 4 and 15 A <= 352 X (A = 12 P + 16 + 4 contact, X = 4^P): the root that walks row two once more (law
   lin3xx6_cover.occ_threeE_B, walk lin3xv7_slot.three_walk). root_classes11 : every root is direct, or again with 15 A <= 352 X. *)
Import lin3e221_loop lin3ya1_cond lin3ya1_parts.
Local Notation k n0 := (level (S n0)).
Local Notation C n0 := (lin3e671_law.rootDate (k n0)).
Local Notation contact := lin3x05_guard.contact.
Local Notation X n0 := (4^Z.of_nat (lin3e223_place.upperP (k n0)))%Z.
Local Notation A n0 := (12*Z.of_nat (lin3e223_place.upperP (k n0))+16+4*contact (k n0))%Z.
Theorem occ_three_again n0 z : k n0=z+7 -> (64<=lin3e83_law.pK (k n0))%Z -> C n0 mod 4=3 -> (15*A n0<=352*X n0)%Z -> lin3ya6_proot.rootAgain n0 z.
Proof.
 intros Kz P64 M Hl mm St. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC.
 pose proof (lin3ya6_k3.three_price (k n0) K M Hl) as Pr.
 exists (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)). split;[reflexivity|]. split;[|exact (lin3xx6_cover.occ_threeE_B n0 K M Hl)].
 exact (lin3xv7_slot.three_walk n0 z mm Kz P64 BC M (proj2 (proj2 Pr)) Hl (lin3ya6_proot.vis n0 z mm St)).
Qed.
Theorem root_classes11 n0 z : k n0=z+7 -> (64<=lin3e83_law.pK (k n0))%Z ->
 lin3ya6_proot.rootDirect n0 z \/ (C n0 mod 4=3 /\ (15*A n0<=352*X n0)%Z /\ lin3ya6_proot.rootAgain n0 z).
Proof.
 intros Kz P64. destruct (lin3ya6_miss9.root_classes10 n0 z Kz P64) as [D|[(M & H & R)|(M & _ & H)]].
 - left. exact D.
 - right. split;[exact M|]. split;[|exact R]. pose proof (lin3w22_mid.upper_big (k n0) ltac:(lia)) as U. lia.
 - right. split;[exact M|]. split;[exact H|exact (occ_three_again n0 z Kz P64 M H)].
Qed.
End lin3ya6_level6.

Module lin3ze1_level.
(* Every pinch and fold level steps. reg_step10 : lin3ex1_levels.stepAt k for every k >= 9 with k mod 4 = 2 or 3.
   row_state10 : k >= 9 at a pinch or fold: every row j + 5 <= k has a state of lin3ze1_cover; a one-short carrying row by lin3xz9_law.carry_one whether
   or not the row above is tied (that row is read from F1 by lin3ze1_read). reg_stop : a stop at every such root. level_of : the step from the stop, the
   root and the rows, for any Gap of the rows. *)
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean
 lin3ya6_lcover lin3xx7_cover lin3xz1_state lin3ze1_cover lin3ya1_cond lin3ya1_parts lin3ex1_levels.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Opaque lin3e227_upper.tollL lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Local Notation kk n0 := (level (S n0)).
Lemma level_five k : 9<=k -> level (S (k-5))=k. Proof. intro K. unfold level. lia. Qed.
Theorem lift_old n0 j st : let k:=level (S n0) in 6<=k -> j+5<=k -> lin3xy4_cover.GoodY k j st -> exists st',GoodT k j st'.
Proof.
 intros k K J (U13 & G). destruct st as [s|c Bd nx].
 - exists (Old s). exact (conj U13 G).
 - destruct G as (A & Tl & W). destruct c.
   + specialize (W eq_refl). exists (Any true (lin3xy4_rows.wideBody n0 j) (fun _ _=>FE)). split;[exact U13|]. split;[exact (old_any _ _ _ _ _ (lin3xy4_rows.any_wide n0 j K J W))|]. split;[exact Tl|]. intros _. exact (proj1 (proj2 W)).
   + exists (Any false Bd (fun _=>nx)). split;[exact U13|]. split;[exact (old_any _ _ _ _ _ A)|]. split;[exact Tl|discriminate].
Qed.
Theorem row_state10 k j : 9<=k -> k mod 4=2 \/ k mod 4=3 -> j+5<=k -> exists st,GoodT k j st.
Proof.
 intros K9 M J. pose proof (level_five k K9) as E. assert (Kz:level (S (k-5))=(k-7)+7) by (rewrite E;clear -K9;lia). assert (Z1:1<=k-7) by (clear -K9;lia).
 pose proof (lin3xz3_rowcov.row_state8 (k-5) j) as Q. pose proof (lift_old (k-5) j) as Lf. pose proof (c24 (k-5) (k-7) Kz) as C2. rewrite E in Q,Lf,C2. cbv zeta in Q,Lf.
 assert (K:6<=k) by lia. pose proof (lin3xy4_law.floor_of k j K J) as U49. assert (F:13<=rU k j) by (clear -U49;lia).
 assert (Eg:1<=j -> S (rU k j)=rM k j -> (price k j<rowToll k j)%Z -> exists st,GoodT k j st).
 { intros J1 Jm Tl. destruct (lin3xz1_rows.edge_any k j K J J1 Jm Tl) as [(Bd & nx & A)|(Cap & M4 & A)];[exists (Any false Bd nx);split;[exact F|];split;[exact A|];split;[exact Tl|discriminate]|].
   assert (U12:12<=rU k j) by (clear -F;lia). exists (Any true (lin3xz9_law.carryBody k j) lin3xz9_law.carryNx). split;[exact F|]. split;[|split;[exact Tl|intros _;exact M4]].
   exact (lin3xz9_law.carry_one k j ltac:(lia) J J1 (conj M4 (conj Jm (conj U12 A))) Cap). }
 destruct (Q ltac:(lia) J C2 (fun i Ei=>Nat.le_trans 13 49 _ ltac:(clear;lia) (lin3xy4_law.floor_of k i K ltac:(clear -Ei J;lia)))) as [(st & G)|[(A & J1 & Jm)|(J1 & Jm & Cap)]].
 - exact (Lf st K J G).
 - exact (Eg J1 Jm (proj2 (proj1 (missL_form k j A)))).
 - exact (Eg J1 Jm (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j K ltac:(lia)))).
Qed.
Theorem level_of n0 z (Gap:nat->nat->Prop) : kk n0=z+7 -> 0<=z -> kk n0 mod 4=2 \/ kk n0 mod 4=3 -> (64<=lin3e83_law.pK (kk n0))%Z -> stopC n0 z ->
 (forall j,j+5<=kk n0 -> (forall i,j=S i -> 13<=rU (kk n0) i) -> (exists st,GoodT (kk n0) j st) \/ Gap (kk n0) j) ->
 lin3ya6_lean.steps n0 z \/ exists j,j+5<=kk n0 /\ Gap (kk n0) j.
Proof.
 intros Kz Z1 Rg P64 (mm & St) Row. destruct (lin3ya6_level6.root_classes11 n0 z Kz P64) as [D|(M & Hx & R0)].
 - destruct (lin3ze1_cover.rows_cover n0 z Kz Z1 Rg Gap Row) as [(B & En & Rw)|G];[left|right;exact G].
   destruct (D mm St) as (R & Wk & La). exact (lin3ya6_lean.product_BL n0 z mm R B Kz St Wk La En (Rw _)).
 - pose proof (Z.pow_nonneg 4 (Z.of_nat (lin3e223_place.upperP (kk n0))) ltac:(lia)) as X0.
   destruct (lin3ze1_cover.rows_cover_again n0 z Kz Z1 Rg Gap Row M ltac:(lia)) as [(B & B1 & En & Rw)|G];[left|right;exact G].
   destruct (R0 mm St) as (R & Ef & Wk & La). rewrite <-Ef in Rw. exact (lin3ya6_lean.product_againL n0 z mm R B B1 Kz St Wk La En Rw).
Qed.
Theorem reg_stop n0 z : level (S n0)=z+7 -> 0<=z -> level (S n0) mod 4=2 \/ level (S n0) mod 4=3 -> stopC n0 z.
Proof.
 intros Kz Z1 M. pose proof (lin3ya1_gaps.scale64 (level (S n0)) ltac:(clear - Kz;lia)) as P64.
 assert (St:lin3xv1_cover.StopAt (S n0) z) by exact (lin3ya5_stops.reg_stop n0 z Kz Z1 P64 M).
 destruct St as [H|(_ & _ & H)];eexists;exact H.
Qed.
Theorem reg_step10 k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k.
Proof.
 intros K M. pose proof (level_five k K) as E.
 assert (Kz:level (S (k-5))=(k-7)+7) by (rewrite E;clear -K;lia). assert (Z1:0<=k-7) by (clear -K;lia).
 assert (M':level (S (k-5)) mod 4=2 \/ level (S (k-5)) mod 4=3) by (rewrite E;exact M).
 destruct (level_of (k-5) (k-7) (fun _ _=>False) Kz Z1 M' (lin3ya1_gaps.scale64 (level (S (k-5))) ltac:(clear -Kz;lia)) (reg_stop (k-5) (k-7) Kz Z1 M') ltac:(rewrite E;intros j J _;left;exact (row_state10 k j K M J))) as [S|(j & _ & [])].
 exact (reg_stepAt k K M (fun src Start Nx=>S src Start (lin3v05_end.entW_next _ _ _ Nx))).
Qed.
End lin3ze1_level.

Module lin3zf0_level.
(* Level 7 by the general step: rows settled by tie or paid, then lin3ze1_level.level_of at n0=2, z=0 *)
Theorem settled k j : 6<=k -> j+4<=k -> 24<=lin3e671_law.rootDate k -> (forall i,j=S i -> 13<=lin3xu0_row.rU k i) -> 13<=lin3xu0_row.rU k j ->
 lin3xu0_row.rU k j=lin3xu0_row.rM k j \/ lin3xv6_cover.paid k j -> lin3ze1_cover.GoodT k j (lin3xz1_state.Old (lin3ya6_lcover.kindE k j)).
Proof.
 intros K J Cb H U13 S0. pose proof (lin3xv6_kind.zero_low k j K J Cb H) as Z0. destruct (lin3xu0_row.date_stop k j K) as (Le & _ & _).
 split;[exact U13|]. split;[reflexivity|].
 assert (E:exists s,lin3ya6_lcover.kindE k j=lin3xv4_state.Reg s /\ lin3xv6_kind.kindOf k j=s /\ s<>lin3xu0_state.Carry /\ lin3xu0_state.Fact k j s).
 { destruct S0 as [E|P].
   - exists lin3xu0_state.Tie. split;[exact (lin3ya6_lcover.tie_reg k j E)|]. split;[exact (proj2 (lin3xv6_cover.tie_kind k j) E)|]. split;[discriminate|exact E].
   - exists lin3xu0_state.Paid. split;[exact (lin3ya6_lcover.paid_reg k j K J P)|]. split;[exact (proj2 (lin3xv6_cover.kind_paid k j) P)|]. split;[discriminate|]. destruct P as (N & T). split;[lia|exact T]. }
 destruct E as (s & E1 & E2 & E3 & F). rewrite E1. split;[|intro X;injection X;exact E3].
 split;[exact U13|]. split;[intros _;split;[exact U13|];rewrite E2;exact (conj F Z0)|]. rewrite E1. exact (conj F Z0).
Qed.
Theorem rows7 j : j<=2 -> exists st,lin3ze1_cover.GoodT 7 j st.
Proof.
 intro J. pose proof lin3zf0_dates.date0 as (A0 & P0). pose proof lin3zf0_dates.final7 as M0. pose proof lin3zf0_dates.date1 as (A1 & M1). pose proof lin3zf0_dates.date2 as (A2 & M2).
 eexists. apply settled;[lia|lia|rewrite (proj1 lin3e697_seven.root_seven);lia| | |].
 - intros i ->. destruct i as [|[|i]];[rewrite A0|rewrite A1|];(clear - J;lia).
 - destruct j as [|[|[|j]]];[rewrite A0|rewrite A1|rewrite A2|];(clear - J;lia).
 - destruct j as [|[|[|j]]];[right;split;[rewrite A0,M0;lia|exact P0]|left;rewrite A1,M1;reflexivity|left;rewrite A2,M2;reflexivity|lia].
Qed.
Theorem step7 : lin3ya6_lean.steps 2 0.
Proof.
 destruct (lin3ze1_level.level_of 2 0 (fun _ _=>False) eq_refl (le_n _) (or_intror eq_refl) (lin3ya1_gaps.scale64 7 ltac:(lia))
  (lin3ze1_level.reg_stop 2 0 eq_refl (le_n _) (or_intror eq_refl)) (fun j J _=>or_introl (rows7 j ltac:(change (j+5<=7) in J;lia)))) as [S|(j & _ & [])].
 exact S.
Qed.
Theorem level7 (src:Q*tape) : c0 -[lin3r_rules.tm]->+ src -> lin3v05_end.entW 2 0 src -> exists dst,src -[lin3r_rules.tm]->+ dst /\ lin3i22_rear.nextAt 3 1 false (lin3v05_end.Wk 4 1) dst.
Proof. exact (step7 src). Qed.
End lin3zf0_level.
