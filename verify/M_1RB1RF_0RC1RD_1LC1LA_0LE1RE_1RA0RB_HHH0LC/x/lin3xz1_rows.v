(* lin3xz1_rows (stage lin3xz1, work/lin3xz1/gen13.py): THE ONE-SHORT ROWS OF THE LADDER, date rU k j, deadline rM k j = S (rU k j), 1 <= j, j + 5 <= k, k >= 7.
     edge_state : a slot read from FE and from F1, with its visit, is a state of lin3xz1_state (exit edgeF f f1; f when the deadline is raised);
     edge_missed : every price between AP and the toll, both parities;  edge_odd, edge_two, edge_strip : prices at most AP at odd dates, at 2 mod 4, on the strips;
     edge_zero k j : what is left: date 0 mod 4 and 15 A <= 352 X (the carrying row) or 399.9 X < 15 A <= 472 X (the cell);  edge_any : a state or edge_zero.
   Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xz1_walk lin3xz1_saved lin3xz1_miss lin3xz1_far lin3xz1_plain lin3xz1_spent lin3xz1_strip lin3xz1_band lin3xz3_adic lin3xz3_band lin3xz4_num lin3xw4_res lin3xw4_visit lin3xv4_visit lin3e772_rich lin3e767_fund lin3e767_walk lin3e566_stream lin3e645_wide lin3xu8_good lin3e774_third lin3e40_w4 lin3h101_row lin3e722_gap lin3e288_reserve lin3xy4_law lin3e305_room lin3i12_fee.
From L3 Require lin3xz2_num lin3xz2_row lin3xz2_tie lin3xy4_cut lin3xy4_pass lin3xy4_raise lin3xy4_state lin3xy4_rows lin3xy4_gate lin3xy4_grow lin3xy4_cell lin3h78_wide lin3w11_rows lin3xx7_cover lin3xi2_spent lin3xi2_seed lin3xi2_visit lin3e786_test lin3i49_final lin3f34_rows lin3xy1_near lin3xx7_law lin3xx7_pass lin3xy4_grow lin3xw3_cover lin3xw9_cover lin3xw9_top lin3xw4_row lin3xw4b_row lin3xu2_core lin3e772_index lin3ya8_z_xv4_entry lin3xw4b_cover lin3xy0_row lin3ya6_lean lin3ya6_gone lin3ya6_rows lin3ya6_parts lin3xv4_link lin3xv4_prod lin3xv4_pass lin3xv4_entry lin3ya8_z_xv4_link lin3ya8_z_xv4_state lin3ya8_z_xv4_prod lin3ya8_z_xt0_tall lin3ya8_z_xu0_level lin3xu0_level lin3xu0_row lin3xu0_arr lin3xu8_pass lin3xs6_z_f10_guard lin3f27_link lin3f27_fold lin3i49_form lin3i48_shape lin3e671_law lin3e668_law lin3e223_place lin3x05_guard lin3x05_shape lin3e573_order lin3e659_bound lin3e570_row lin3e227_upper lin3e9_unit lin3e714_train lin3w48_c_w12_level lin3xe2_num lin3w12_guards lin3h78_wide lin3e584_row lin3xs4_parts lin3e42_fast lin3e38_sz lin3w11_rows lin3f34_rows lin3ya6_three.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean lin3ya6_lcover lin3xy0_cover lin3xx7_cover lin3xz1_state.
Import ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation RowsL := lin3ya8_z_xv4_prod.RowsL.
Local Notation again := lin3ya6_three.again.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Opaque lin3e227_upper.tollL AP valueAt wideMarker lin3e570_row.rowPrice rootDate lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Notation rowsX := lin3xy4_grow.rowsX.
Local Notation rowDate := lin3xw4_row.rowDate.
Local Notation Untied k j := (rU k j<rM k j).
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation tm := lin3r_rules.tm.
Definition edge_zero (k j:nat) : Prop := S (rU k j)=rM k j /\ (price k j<=AP (dP (rD k j)))%Z /\ rU k j mod 4=0 /\
 ((15*chargeAt (dP (rD k j)) (price k j)<=352*top k j)%Z \/ (3999*top k j<150*chargeAt (dP (rD k j)) (price k j) /\ 15*chargeAt (dP (rD k j)) (price k j)<=472*top k j)%Z).
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Hypothesis J1 : 1<=j.
Hypothesis Jm : S (rU k j)=rM k j.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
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
Lemma digits1 : lin3e716_turn.digitOK d r (S u).
Proof.
 pose proof date49. destruct (lin3xu0_row.row_ready k j K J ltac:(lia)) as (V & Li & _ & _ & _ & Mk).
 destruct (next_paid k j d r u K (lin3xu0_row.row_is k j K J) ltac:(lia) (past_ceiling k j K J ltac:(lia))) as (_ & Ma).
 unfold lin3e716_turn.digitOK. apply Mk;[lia|]. pose proof (Nat.div_mod_eq u 2). pose proof (Nat.div_mod_eq (S u) 2). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)). lia.
Qed.
Lemma sizes1 : 976<=P /\ (AP P=8*X-3*Z.of_nat P-12)%Z /\ (3*tollL P=32*X-9*Z.of_nat P-20)%Z /\ (65536*(Z.of_nat P+2)<X)%Z /\ (AP P<tollL P)%Z.
Proof.
 pose proof (proj1 (lin3xu0_row.row_reg k j K J)) as Rs0. pose proof (proj1 Rs0) as Big. split;[exact Big|]. split;[exact (lin3h78_wide.ap_form _ Rs0)|]. split;[exact (lin3h78_wide.toll_form _ Rs0)|].
 split;[exact (lin3w11_rows.size_pow _ Big)|exact (lin3xy0_row.toll_ap k j K J)].
Qed.
(* ONE STATE FROM A SLOT *)
Definition visits1 (Sl:list run->list run) : Prop := forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S u) A -> A R u z c -> lin3e729_caller.returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (afterPasses d r (S u) (u/2) (S u) (Sl R)) (S u) [] dst.
Theorem edge_state Sl f f1 : (y<tollL P)%Z -> visits1 Sl -> (forall mg,rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotE P mg f Sl) -> (forall mg,rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg f1 Sl) ->
 lin3e725_tag.pricesFit d r (S u) (u/2) -> (u mod 4=3 -> f=F1) ->
 AnyF k j false (fun b T=>afterPasses d r (S u) (u/2) (lin3xu0_state.lim k j b) (Sl T)) (fun b fr=>if b then f else lin3xz1_walk.edgeF f f1 fr).
Proof.
 intros Tl Vs RE R1 Tg E3. pose proof date49 as U49. pose proof sizes1 as (Big & _). pose proof (lin3xu0_row.row_plain k j K J) as Pl. destruct (lin3xv6_link.rok j) as (R0 & R0').
 destruct (lin3xu0_row.row_ready k j K J ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 unfold AnyF. cbv zeta. split;[lia|]. split;[lia|]. split.
 { intros A R U z c0 Fl Wv Ch St Rt. cbn [Child] in Ch. subst U. cbn [lin3xu0_state.lim]. rewrite <-Jm in Wv|-*. exact (Vs A R z c0 Fl Wv St Rt). }
 split;[intro T;exact (lin3xy4_raise.raise_tail k j K J ltac:(lia) (Sl T) Tl)|]. split.
 { intros b fr lo hi Rs Lo Hi. destruct b;cbn [lin3xu0_state.lim] in *.
   - destruct (Rs eq_refl) as (Ok & Nf). unfold lin3xu0_state.raisedOK in Ok. cbv zeta in Ok. rewrite <-Jm in Ok,Hi|-*. destruct Ok as [Sv|Sp].
     + assert (W0:0<wideMarker d r (S u)) by exact (saved_pos k j (S u) K J ltac:(lia) Sv).
       exact (lin3xz1_saved.saved_raised d r u (S j) Pl ready1 ltac:(lia) over1 Tg W0 Sl f _ fr lo hi Big clear1 (RE _ R0 R0') R0 R0' Lo Hi).
     + exact (lin3xz1_walk.raised_walk d r u Big ltac:(lia) Tg Pl Rp Li clear1 digits1 Sl f _ fr lo hi (RE _ R0 R0') Sp Nf R0 Lo Hi).
   - rewrite <-Jm in Hi|-*. exact (lin3xz1_walk.zero_walk d r u Big ltac:(lia) Tg Sl f f1 _ fr lo hi (RE _ R0 R0') (R1 _ R0 R0') R0 Lo Hi). }
 split;[discriminate|]. split;[intros E;exfalso;lia|].
 intros M b f0 Nf. rewrite (E3 M). destruct b;[reflexivity|]. destruct f0;try reflexivity. exfalso. exact (Nf eq_refl).
Qed.
Definition someState : Prop := exists Bd nx,AnyF k j false Bd nx.
(* ---- MISSED ROWS *)
Theorem band1 : u mod 2=0 -> (AP P<y)%Z -> (100*y<867*X)%Z -> lin3xz3_band.bandRow d r u (S j) (lin3xz3_adic.floorR k j).
Proof.
 intros Ev Lo Hi. pose proof date49 as U49. pose proof sizes1 as (Big & Ap & _ & Sp & _). destruct (lin3xw4_row.row_scale k j K J) as (H2 & _).
 unfold lin3xz3_band.bandRow. cbv zeta. change (rowPrice d r u) with y.
 split;[exact (lin3xu0_row.row_reg k j K J)|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[exact kap1|]. split;[exact ready1|]. split;[lia|]. split;[exact over1|]. split;[exact Lo|]. split;[exact Hi|]. split;[|exact early1].
 split;[exact Ev|]. split;[exact H2|]. split.
 { unfold lin3xz3_adic.floorR. clear. destruct j as [|[|z]];[change (k+7<8*(k+0)+72)|change (k+9<8*(k+1)+72)|change (lin3e270_range.span k (lin3e584_row.rowIndex z)<8*(k+S (S z))+72);unfold lin3e270_range.span,lin3e584_row.rowIndex];lia. }
 split;[exact (lin3xw4_res.row_windowed k j y K J digit1)|].
 refine (lin3xz3_adic.row_adicAt2 k j K J d r u (proj1 (lin3xu0_row.row_is k j K J)) (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_kap k j K J) (lin3xu0_row.row_size k j K J) _).
 replace (Z.of_nat (k+j+10)) with (Z.of_nat k+Z.of_nat j+10)%Z by (clear;lia). exact (lin3xz4_num.date_far k j K J5).
Qed.
Lemma lean_three : u mod 4=3 -> lin3xv4_link.leanFront u=F1. Proof. intro M. unfold lin3xv4_link.leanFront. rewrite M. reflexivity. Qed.
Theorem edge_missed : (AP P<y)%Z -> (y<tollL P)%Z -> someState.
Proof.
 intros Lo Hi. pose proof date49 as U49. pose proof sizes1 as (Big & Ap & Ft & Sp & _). pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (lin3xu0_row.row_plain k j K J) as Pl.
 destruct (Z_lt_ge_dec (100*y) (867*X)) as [B|B].
 - destruct (Nat.eq_dec (u mod 2) 0) as [Ev|Ev].
   + pose proof (band1 Ev Lo B) as H. do 2 eexists. apply (edge_state (lin3xz3_band.bandSlot (lin3xz3_adic.floorR k j) d r u) (lin3xz3_band.bandFront P y u) (lin3xz3_band.bandFront P y u) Hi).
     * intros A R z c Fl Wk St Rt. exact (lin3xz3_band.band_visit d r u (S j) _ H A (S u) R z c Fl Wk ltac:(lia) St Rt).
     * intros mg R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz3_band.band_slot d r u (S j) _ H mg R0 R1)).
     * intros mg R0 R1. exact (lin3xz1_band.band_read1 d r u (S j) _ H mg R0 R1).
     * exact (lin3xz1_band.band_tags d r u (S j) _ H).
     * intro M. exfalso. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). lia.
   + assert (H:lin3xz1_miss.missDate d r u (S j)).
     { unfold lin3xz1_miss.missDate. cbv zeta. change (rowPrice d r u) with y. split;[exact RA|]. split;[exact Pl|]. split;[exact kap1|]. split;[exact ready1|]. split;[lia|]. split;[lia|]. split;[exact over1|]. split;[exact Lo|]. split;[lia|]. split;[intro E;exfalso;exact (Ev E)|exact (conj early1 clear1)]. }
     do 2 eexists. apply (edge_state (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r u)) (lin3xv4_link.leanFront u) (lin3xz1_miss.missF1 u) Hi).
     * intros A R z c Fl Wk St Rt. exact (lin3xz1_miss.miss_visit d r u (S j) H A R z c Fl Wk St Rt).
     * intros mg R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz1_miss.miss_read d r u (S j) H mg R0 R1)).
     * intros mg R0 R1. exact (lin3xz1_miss.miss_read1 d r u (S j) H mg R0 R1).
     * exact (lin3xz1_miss.miss_tags d r u (S j) H).
     * exact lean_three.
 - assert (H:lin3xz1_far.farDate d r u (S j) (lin3xz4_num.fr k j)).
   { unfold lin3xz1_far.farDate. cbv zeta. change (rowPrice d r u) with y. split;[exact RA|]. split;[exact Pl|]. split;[exact kap1|]. split;[exact ready1|]. split;[lia|]. split;[lia|]. split;[exact over1|]. split;[lia|].
     split;[exact (lin3xz4_num.row_under k j K J5 Hi)|]. split;[exact (lin3xz4_num.row_floor k j K J5)|exact (conj early1 clear1)]. }
   do 2 eexists. apply (edge_state (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r u)) (lin3xv4_link.leanFront u) (lin3xz1_miss.missF1 u) Hi).
   * intros A R z c Fl Wk St Rt. exact (lin3xz1_far.far_visit d r u (S j) _ H A R z c Fl Wk St Rt).
   * intros mg R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz1_far.far_read d r u (S j) _ H mg R0 R1)).
   * intros mg R0 R1. exact (lin3xz1_far.far_read1 d r u (S j) _ H mg R0 R1).
   * exact (lin3xz1_far.far_tags d r u (S j) _ H).
   * exact lean_three.
Qed.
(* ---- PRICE AT MOST AP *)
Hypothesis Cap : (y<=AP P)%Z.
Lemma toll1 : (y<tollL P)%Z. Proof. pose proof sizes1 as (_ & _ & _ & _ & T). lia. Qed.
Lemma plain1 : lin3xz1_plain.plainDate d r u (S j).
Proof.
 pose proof date49. unfold lin3xz1_plain.plainDate. cbv zeta. change (rowPrice d r u) with y.
 split;[exact (lin3xu0_row.row_reg k j K J)|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[exact ready1|]. split;[lia|]. split;[exact Cap|]. split;[exact toll1|exact (conj early1 clear1)].
Qed.
Theorem edge_odd : u mod 2=1 -> someState.
Proof.
 intro Od. pose proof plain1 as H. do 2 eexists. apply (edge_state (lin3xz1_plain.oddSlot d r u) (lin3xe2_row.lowFront u) (lin3xz1_plain.oddF1 u) toll1).
 - intros A R z c Fl Wk St Rt. exact (lin3xz1_plain.odd_visit d r u (S j) H Od A R z c ltac:(rewrite Jm;exact (lin3xu0_row.date_stop k j K)) Fl Wk St Rt).
 - intros mg R0 R1. exact (lin3xz1_plain.odd_E d r u (S j) H Od mg R0 R1).
 - intros mg R0 R1. exact (lin3xz1_plain.odd_F1 d r u (S j) H Od mg R0 R1).
 - exact (lin3xz1_plain.tags_half d r u (S j) H).
 - intro M. unfold lin3xe2_row.lowFront. rewrite M. reflexivity.
Qed.
Theorem row_train : (15*chargeAt P y<=352*X)%Z -> lin3e774_inside.trainPrice d y.
Proof.
 intro Ch. pose proof positive1 as Po. pose proof digit1 as Dg. split;[exact Po|]. split;[exact Ch|]. clear Ch Cap. revert Po Dg. unfold price.
 destruct j as [|[|i]];[exfalso;lia| |].
 - intros Po Dg. change (rD k 1) with (lin3e41_fin.d4K k 0 0 0) in *.
   assert (H1:dh (lin3e41_fin.d4K k 0 0 0)=k+9) by reflexivity. assert (H2:dc (lin3e41_fin.d4K k 0 0 0)=lin3e40_w4.c4h k) by reflexivity. rewrite H1,H2 in Dg.
   exact (lin3e774_third.third_good k _ ltac:(clear -K;lia) Dg).
 - intros Po Dg Mi. destruct (lin3e645_wide.all_width k i K ltac:(lia)) as (W3 & W4). unfold lin3e581_range.childH in W3,W4.
   exact (lin3xu8_good.profile_good k i _ ltac:(lia) ltac:(lia) ltac:(lia) Dg Mi).
Qed.
Lemma room1 : u mod 4=2 -> (15*chargeAt P y<=352*X)%Z -> (lin3e34_tr.MRof P (rowPrice d r u)<=Z.of_N (lin3e767_fund.slotFee d r u)-4)%Z.
Proof.
 intros M Ch. pose proof date49 as U49. pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (lin3xu0_row.row_plain k j K J) as Pl. destruct (ready1 ltac:(lia)) as (_ & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof early1 as Ea. set (h:=lin3e565_tail.thirdLength u).
 assert (Eu:u=S (lin3e565_seed.thirdDate h)).
 { unfold h,lin3e565_tail.thirdLength,lin3e565_seed.thirdDate. pose proof (Nat.div_mod u 4 ltac:(lia)). pose proof (Nat.div_mod (u-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). lia. }
 unfold lin3e565_seed.thirdDate in Eu.
 assert (Rc:lin3e288_reserve.rich P (lin3e566_stream.rowGap d r h)).
 { destruct (lin3i49_form.token_row d r h RA (proj1 (proj2 Pl)) L2 ltac:(intros a Ha;unfold lin3e565_seed.thirdDate in Ha;apply Ea;lia)) as (z & ((Lo & _) & _) & ->).
   pose proof (lin3e722_gap.paid_space P ltac:(pose proof (proj1 (proj1 RA));lia)) as Sp. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. unfold lin3e288_reserve.rich. rewrite Z2N.id by lia. lia. }
 destruct (Ea (lin3e565_seed.thirdDate h) ltac:(unfold lin3e565_seed.thirdDate;lia)) as (Q0 & _).
 unfold lin3e767_fund.slotFee. cbv zeta. fold h. apply (lin3e772_rich.full_paid P _ _ _ RA Rc Q0). unfold lin3e772_index.chargeAt in Ch. change (rowPrice d r u) with y. lia.
Qed.
Theorem edge_two : u mod 4=2 -> (15*chargeAt P y<=352*X)%Z -> someState.
Proof.
 intros M Ch. pose proof plain1 as H. do 2 eexists. apply (edge_state (lin3e729_slots.slotRuns P (lin3xz1_spent.fields d r u)) F1 FV toll1).
 - intros A R z c Fl Wk St Rt. exact (lin3xz1_spent.spent_visit1 d r u (S j) H M A R z c over1 (row_train Ch) (room1 M Ch) Fl Wk St Rt).
 - intros mg R0 R1. exact (lin3xz1_spent.spent_E d r u (S j) H M mg R0 R1).
 - intros mg R0 R1. exact (lin3xz1_spent.spent_F1 d r u (S j) H M mg R0 R1).
 - exact (lin3xz1_plain.tags_half d r u (S j) H).
 - reflexivity.
Qed.
Theorem edge_strip : u mod 2=0 -> (352*X<15*chargeAt P y)%Z ->
 (u mod 4=2 \/ (150*chargeAt P (lin3xu2_core.lowered P (if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) y)<=3999*X)%Z) -> someState.
Proof.
 intros Ev Lo Rm. set (n:=if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) in *. pose proof date49 as U49. pose proof sizes1 as (Big & Ap & _ & Sp & _).
 assert (On:lin3xu2_core.onStrip P n y).
 { assert (E1:(lin3e774_residue.scale P=4*lin3e774_residue.scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
   unfold n,lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold lin3e772_index.chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (lin3e774_residue.scale P) in *.
   destruct (Z.leb_spec (15*(12*Z.of_nat P+16+4*y)) (472*lin3e774_residue.scale P));cbn [lin3xu2_seed.raise];rewrite ?lin3e774_residue.scaleS;replace (S (P-1)) with P by lia;lia. }
 destruct (lin3xw4_row.row_scale k j K J) as (H2 & H3).
 assert (Pn:n<=P/2 /\ P/2<=P) by (assert (1<=P/2) by (apply Nat.div_le_lower_bound;lia);assert (P/2<=P) by (apply Nat.Div0.div_le_upper_bound;lia);unfold n;destruct (Z.leb _ _);lia).
 assert (H:lin3xz1_strip.lowEdge d r u (S j) n).
 { unfold lin3xz1_strip.lowEdge. cbv zeta. change (rowPrice d r u) with y. unfold lin3e772_index.chargeAt in Lo.
   split;[exact (lin3xu0_row.row_reg k j K J)|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[exact kap1|]. split;[exact ready1|]. split;[lia|]. split;[lia|]. split;[exact over1|]. split;[lia|]. split;[lia|]. split;[|exact (conj early1 clear1)].
   split;[exact Ev|]. split;[exact Cap|]. split;[exact (conj On Rm)|]. split;[exact H2|]. split;[unfold n;destruct (Z.leb _ _);lia|]. split;[lia|]. exact (lin3xw4_res.row_windowed k j y K J digit1). }
 do 2 eexists. apply (edge_state (lin3xw4_visit.deepSlot (fun P=>lin3xu2_row.cascadeBack P n) d y (lin3e729_caller.returnFields d r u)) (lin3xw4_link.deepFront u) (lin3xw4_link.deepFront u) toll1).
 - intros A R z c Fl Wk St Rt. exact (lin3xz1_strip.low_visit d r u (S j) n H A R z c Fl Wk St Rt).
 - intros mg R0 R1. exact (proj1 (lin3xz1_strip.low_read d r u (S j) n H mg R0 R1)).
 - intros mg R0 R1. exact (proj2 (lin3xz1_strip.low_read d r u (S j) n H mg R0 R1)).
 - exact (lin3xz1_strip.low_tags d r u (S j) n H).
 - intro M. exfalso. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). lia.
Qed.
Theorem edge_low : someState \/ edge_zero k j.
Proof.
 pose proof (Nat.div_mod_eq u 4) as D4. pose proof (Nat.div_mod_eq u 2) as D2. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as M4. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as M2.
 destruct (Nat.eq_dec (u mod 2) 1) as [Od|Od];[left;exact (edge_odd Od)|]. assert (Ev:u mod 2=0) by lia.
 assert (Cs:u mod 4=2 \/ u mod 4=0) by lia. assert (Tp:(top k j=X)%Z) by reflexivity.
 destruct (Z_le_gt_dec (15*chargeAt P y) (352*X)) as [B|B].
 - destruct Cs as [M|M];[left;exact (edge_two M B)|]. right. split;[exact Jm|]. split;[exact Cap|]. split;[exact M|]. left. rewrite Tp. exact B.
 - destruct Cs as [M|M];[left;exact (edge_strip Ev ltac:(lia) (or_introl M))|].
   destruct (Z.leb (15*chargeAt P y) (472*X)) eqn:E.
   + apply Z.leb_le in E. destruct (Z_lt_ge_dec (3999*X) (150*chargeAt P y)) as [C|C];[right;split;[exact Jm|];split;[exact Cap|];split;[exact M|];right;rewrite Tp;exact (conj C E)|].
     left. apply (edge_strip Ev ltac:(lia)). right. rewrite (proj2 (Z.leb_le _ _) E). unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. change (0/4)%Z with 0%Z. rewrite Z.sub_0_r. lia.
   + left. apply (edge_strip Ev ltac:(lia)). right. rewrite E. pose proof sizes1 as (Big & Ap & _ & Sp & _). unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. unfold lin3e772_index.chargeAt,lin3e774_residue.scale.
     rewrite (Nat2Z.inj_succ P),Z.pow_succ_r by lia. replace (2*(4*X)+0)%Z with ((2*X)*4)%Z by ring. rewrite Z.div_mul by lia. lia.
Qed.
End Row.
(* A ONE-SHORT UNPAID ROW: a state, or the carrying row / the cell *)
Theorem edge_any k j : 7<=k -> j+5<=k -> 1<=j -> S (rU k j)=rM k j -> (price k j<rowToll k j)%Z -> (exists Bd nx,AnyF k j false Bd nx) \/ edge_zero k j.
Proof.
 intros K J5 J1 Jm Tl. destruct (Z_le_gt_dec (price k j) (AP (dP (rD k j)))) as [B|B];[exact (edge_low k j K J5 J1 Jm B)|]. left. exact (edge_missed k j K J5 J1 Jm ltac:(lia) Tl).
Qed.
