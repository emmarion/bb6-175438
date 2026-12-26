(* lin3ze3_rows (stage lin3ze3; written by work/lin3ze3/gen_rows.py, the rows' records from lin3xz1_rows): THE ONE-SHORT ROWS THE CHILD READS, date rU k j, deadline rM k j = S (rU k j), 1 <= j, j + 5 <= k, k >= 7.
     short_of : a slot with its visit, the pinch's two readings (its state) and the child's two readings gives lin3ya4_short0.ShortRead;
     short_missed (odd date, AP < y, 100 y < 867 X), short_band (even date, same prices), short_far (867 X <= 100 y < toll), short_strip (even date, y <= AP, 352 X < 15 A, and 2 mod 4 or the room of the lowered price);
     short_over : every price between AP and the toll;   short_split : ShortRead, or exactly what is left (odd dates at most AP, the paid 2 mod 4, lin3xz1_rows.edge_zero).   Level a variable, no cap, no width, no test. *)
From L3 Require lin3ya4_short0 lin3ze2_missed lin3ze3_band lin3ze3_strip lin3xz1_rows.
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
Local Notation visits1 := (lin3xz1_rows.visits1 k j).
Theorem short_of Sl f f1 : (y<tollL P)%Z -> visits1 Sl -> (forall mg,rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotE P mg f Sl) -> (forall mg,rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg f1 Sl) ->
 lin3e725_tag.pricesFit d r (S u) (u/2) -> (u mod 4=3 -> f=F1) ->
 (forall mg,rOK mg -> rOK (mg+1) -> lin3ya4_short0.zeroReadX P f Sl mg /\ lin3ya4_short0.oneRead P f1 Sl mg) -> lin3ya4_short0.ShortRead k j.
Proof.
 intros Tl Vs RE R1 Tg E3 Rd. exists false,Sl,f,f1. split;[exact (lin3xz1_rows.edge_state k j K J5 J1 Jm Sl f f1 Tl Vs RE R1 Tg E3)|]. split;[discriminate|]. exact (conj Tg Rd).
Qed.
Theorem short_missed : u mod 2=1 -> (AP P<y)%Z -> (100*y<867*X)%Z -> lin3ya4_short0.ShortRead k j.
Proof.
 intros Ev Lo B. pose proof (lin3xz1_rows.date49 k j K J5) as U49. pose proof (lin3xz1_rows.sizes1 k j K J5 J1 Jm) as (Big & Ap & Ft & Sp & _). pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (lin3xu0_row.row_plain k j K J) as Pl.
 assert (H:lin3xz1_miss.missDate d r u (S j)).
     { unfold lin3xz1_miss.missDate. cbv zeta. change (rowPrice d r u) with y. split;[exact RA|]. split;[exact Pl|]. split;[exact (lin3xz1_rows.kap1 k j K J5 J1 Jm)|]. split;[exact (lin3xz1_rows.ready1 k j K J5 J1 Jm)|]. split;[lia|]. split;[lia|]. split;[exact (lin3xz1_rows.over1 k j K J5 J1 Jm)|]. split;[exact Lo|]. split;[lia|]. split;[intro E;exfalso;lia|exact (conj (lin3xz1_rows.early1 k j K J5 J1 Jm) (lin3xz1_rows.clear1 k j K J5 J1 Jm))]. }
 apply (short_of (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r u)) (lin3xv4_link.leanFront u) (lin3xz1_miss.missF1 u) ltac:(lia)).
 - intros A R z c Fl Wk St Rt. exact (lin3xz1_miss.miss_visit d r u (S j) H A R z c Fl Wk St Rt).
 - intros mg R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz1_miss.miss_read d r u (S j) H mg R0 R1)).
 - intros mg R0 R1. exact (lin3xz1_miss.miss_read1 d r u (S j) H mg R0 R1).
 - exact (lin3xz1_miss.miss_tags d r u (S j) H).
 - exact (lin3xz1_rows.lean_three k j).
 - exact (lin3ze2_missed.miss_reads d r u (S j) H).
Qed.
Theorem short_far : (867*X<=100*y)%Z -> (y<tollL P)%Z -> lin3ya4_short0.ShortRead k j.
Proof.
 intros B Hi. pose proof (lin3xz1_rows.date49 k j K J5) as U49. pose proof (lin3xz1_rows.sizes1 k j K J5 J1 Jm) as (Big & Ap & Ft & Sp & _). pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (lin3xu0_row.row_plain k j K J) as Pl.
 assert (H:lin3xz1_far.farDate d r u (S j) (lin3xz4_num.fr k j)).
   { unfold lin3xz1_far.farDate. cbv zeta. change (rowPrice d r u) with y. split;[exact RA|]. split;[exact Pl|]. split;[exact (lin3xz1_rows.kap1 k j K J5 J1 Jm)|]. split;[exact (lin3xz1_rows.ready1 k j K J5 J1 Jm)|]. split;[lia|]. split;[lia|]. split;[exact (lin3xz1_rows.over1 k j K J5 J1 Jm)|]. split;[lia|].
     split;[exact (lin3xz4_num.row_under k j K J5 Hi)|]. split;[exact (lin3xz4_num.row_floor k j K J5)|exact (conj (lin3xz1_rows.early1 k j K J5 J1 Jm) (lin3xz1_rows.clear1 k j K J5 J1 Jm))]. }
 apply (short_of (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r u)) (lin3xv4_link.leanFront u) (lin3xz1_miss.missF1 u) Hi).
 - intros A R z c Fl Wk St Rt. exact (lin3xz1_far.far_visit d r u (S j) _ H A R z c Fl Wk St Rt).
 - intros mg R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz1_far.far_read d r u (S j) _ H mg R0 R1)).
 - intros mg R0 R1. exact (lin3xz1_far.far_read1 d r u (S j) _ H mg R0 R1).
 - exact (lin3xz1_far.far_tags d r u (S j) _ H).
 - exact (lin3xz1_rows.lean_three k j).
 - exact (lin3ze2_missed.far_reads d r u (S j) _ H).
Qed.
Theorem short_band : u mod 2=0 -> (AP P<y)%Z -> (100*y<867*X)%Z -> lin3ya4_short0.ShortRead k j.
Proof.
 intros Ev Lo B. pose proof (lin3xz1_rows.sizes1 k j K J5 J1 Jm) as (Big & Ap & Ft & Sp & _). pose proof (lin3xz1_rows.date49 k j K J5) as U49. pose proof ((lin3xz1_rows.band1 k j K J5 J1 Jm) Ev Lo B) as H.
 apply (short_of (lin3xz3_band.bandSlot (lin3xz3_adic.floorR k j) d r u) (lin3xz3_band.bandFront P y u) (lin3xz3_band.bandFront P y u) ltac:(lia)).
 - intros A R z c Fl Wk St Rt. exact (lin3xz3_band.band_visit d r u (S j) _ H A (S u) R z c Fl Wk ltac:(lia) St Rt).
 - intros mg R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz3_band.band_slot d r u (S j) _ H mg R0 R1)).
 - intros mg R0 R1. exact (lin3xz1_band.band_read1 d r u (S j) _ H mg R0 R1).
 - exact (lin3xz1_band.band_tags d r u (S j) _ H).
 - intro M. exfalso. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). lia.
 - exact (lin3ze3_band.band_short d r u (S j) _ H).
Qed.
Theorem short_over : (AP P<y)%Z -> (y<tollL P)%Z -> lin3ya4_short0.ShortRead k j.
Proof.
 intros Lo Hi. destruct (Z_lt_ge_dec (100*y) (867*X)) as [B|B];[|exact (short_far ltac:(lia) Hi)].
 pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as M2. destruct (Nat.eq_dec (u mod 2) 0) as [Ev|Ev];[exact (short_band Ev Lo B)|exact (short_missed ltac:(lia) Lo B)].
Qed.
Theorem short_strip : (y<=AP P)%Z -> u mod 2=0 -> (352*X<15*chargeAt P y)%Z ->
 (u mod 4=2 \/ (150*chargeAt P (lin3xu2_core.lowered P (if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) y)<=3999*X)%Z) -> lin3ya4_short0.ShortRead k j.
Proof.
 intro Cap.
 intros Ev Lo Rm. set (n:=if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) in *. pose proof (lin3xz1_rows.date49 k j K J5) as U49. pose proof (lin3xz1_rows.sizes1 k j K J5 J1 Jm) as (Big & Ap & _ & Sp & _).
 assert (On:lin3xu2_core.onStrip P n y).
 { assert (E1:(lin3e774_residue.scale P=4*lin3e774_residue.scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
   unfold n,lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold lin3e772_index.chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (lin3e774_residue.scale P) in *.
   destruct (Z.leb_spec (15*(12*Z.of_nat P+16+4*y)) (472*lin3e774_residue.scale P));cbn [lin3xu2_seed.raise];rewrite ?lin3e774_residue.scaleS;replace (S (P-1)) with P by lia;lia. }
 destruct (lin3xw4_row.row_scale k j K J) as (H2 & H3).
 assert (Pn:n<=P/2 /\ P/2<=P) by (assert (1<=P/2) by (apply Nat.div_le_lower_bound;lia);assert (P/2<=P) by (apply Nat.Div0.div_le_upper_bound;lia);unfold n;destruct (Z.leb _ _);lia).
 assert (H:lin3xz1_strip.lowEdge d r u (S j) n).
 { unfold lin3xz1_strip.lowEdge. cbv zeta. change (rowPrice d r u) with y. unfold lin3e772_index.chargeAt in Lo.
   split;[exact (lin3xu0_row.row_reg k j K J)|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[exact (lin3xz1_rows.kap1 k j K J5 J1 Jm)|]. split;[exact (lin3xz1_rows.ready1 k j K J5 J1 Jm)|]. split;[lia|]. split;[lia|]. split;[exact (lin3xz1_rows.over1 k j K J5 J1 Jm)|]. split;[lia|]. split;[lia|]. split;[|exact (conj (lin3xz1_rows.early1 k j K J5 J1 Jm) (lin3xz1_rows.clear1 k j K J5 J1 Jm))].
   split;[exact Ev|]. split;[exact Cap|]. split;[exact (conj On Rm)|]. split;[exact H2|]. split;[unfold n;destruct (Z.leb _ _);lia|]. split;[lia|]. exact (lin3xw4_res.row_windowed k j y K J (lin3xz1_rows.digit1 k j K J5 J1 Jm)). }
 apply (short_of (lin3xw4_visit.deepSlot (fun P=>lin3xu2_row.cascadeBack P n) d y (lin3e729_caller.returnFields d r u)) (lin3xw4_link.deepFront u) (lin3xw4_link.deepFront u) (lin3xz1_rows.toll1 k j K J5 J1 Jm Cap)).
 - intros A R z c Fl Wk St Rt. exact (lin3xz1_strip.low_visit d r u (S j) n H A R z c Fl Wk St Rt).
 - intros mg R0 R1. exact (proj1 (lin3xz1_strip.low_read d r u (S j) n H mg R0 R1)).
 - intros mg R0 R1. exact (proj2 (lin3xz1_strip.low_read d r u (S j) n H mg R0 R1)).
 - exact (lin3xz1_strip.low_tags d r u (S j) n H).
 - intro M. exfalso. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). lia.
 - exact (lin3ze3_strip.low_short d r u (S j) n H).
Qed.
(* WHAT IS LEFT, exactly: prices at most AP at an odd date, at 2 mod 4 with 15 A <= 352 X, and lin3xz1_rows.edge_zero (the carrying row and the cell) *)
Theorem short_split : (y<tollL P)%Z -> lin3ya4_short0.ShortRead k j \/ (y<=AP P)%Z /\ (u mod 2=1 \/ u mod 4=2 /\ (15*chargeAt P y<=352*X)%Z \/ lin3xz1_rows.edge_zero k j).
Proof.
 intro Hi. destruct (Z_lt_ge_dec (AP P) y) as [Lo|Cap0];[left;exact (short_over Lo Hi)|]. assert (Cap:(y<=AP P)%Z) by lia. clear Cap0.
 pose proof (Nat.div_mod_eq u 4) as D4. pose proof (Nat.div_mod_eq u 2) as D2. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as M4. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as M2.
 destruct (Nat.eq_dec (u mod 2) 1) as [Od|Od];[right;split;[exact Cap|];left;exact Od|]. assert (Ev:u mod 2=0) by lia.
 assert (Cs:u mod 4=2 \/ u mod 4=0) by lia. assert (Tp:(top k j=X)%Z) by reflexivity.
 destruct (Z_le_gt_dec (15*chargeAt P y) (352*X)) as [B|B].
 - destruct Cs as [M|M];[right;split;[exact Cap|];right;left;exact (conj M B)|]. right. split;[exact Cap|]. right. right. split;[exact Jm|]. split;[exact Cap|]. split;[exact M|]. left. rewrite Tp. exact B.
 - destruct Cs as [M|M];[left;exact (short_strip Cap Ev ltac:(lia) (or_introl M))|].
   destruct (Z.leb (15*chargeAt P y) (472*X)) eqn:E.
   + apply Z.leb_le in E. destruct (Z_lt_ge_dec (3999*X) (150*chargeAt P y)) as [C|C];[right;split;[exact Cap|];right;right;split;[exact Jm|];split;[exact Cap|];split;[exact M|];right;rewrite Tp;exact (conj C E)|].
     left. apply (short_strip Cap Ev ltac:(lia)). right. rewrite (proj2 (Z.leb_le _ _) E). unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. change (0/4)%Z with 0%Z. rewrite Z.sub_0_r. lia.
   + left. apply (short_strip Cap Ev ltac:(lia)). right. rewrite E. pose proof (lin3xz1_rows.sizes1 k j K J5 J1 Jm) as (Big & Ap & _ & Sp & _). unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. unfold lin3e772_index.chargeAt,lin3e774_residue.scale.
     rewrite (Nat2Z.inj_succ P),Z.pow_succ_r by lia. replace (2*(4*X)+0)%Z with ((2*X)*4)%Z by ring. rewrite Z.div_mul by lia. lia.
Qed.
End Row.
