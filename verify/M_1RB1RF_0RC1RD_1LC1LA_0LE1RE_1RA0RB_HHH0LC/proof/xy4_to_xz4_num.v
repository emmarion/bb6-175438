(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget
 e26_to_e485_digits e27_to_xv8_fall e305_to_e311_small e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e772_index
 e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join e522_to_e566_weight
 e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_h22_four e714_to_x04_gap
 e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e774_to_xf2_cut e775_law_to_law
 e775_to_xu2_fall e83_to_e89_tokj ex7_to_xu3_back exd_to_xx0_root exi_to_exk_root exk_to_xt9_core exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid
 f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact i12_to_w12_guards v18_to_xf4_cut w14_to_xf5_mark
 x11_to_xv9_layers x11_to_xx1_num x48_to_xw8b_two xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xu0_walk xs7_to_xw4_visit xv4_to_ya4_high0 xv7_to_ya4_miss1
 xv9_to_xw4b_read xw2_to_xw2_room xy4_adic_to_rest.
From L3 Require lin3xw8b_read.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.

Module lin3xy4_law.
(* The row laws without the bound 2 (16 k + 80) <= date.
     rowDate k j m : date + 1 < deadline <= m, a saved marker at m - 1; the size of the date comes from lin3xw3_low.date_floor.
     law_low, law_deep, law_train, law_lean : a lin3xx7_law.LawF at every even price strip, whole train and odd lean.  Rows j with j + 5 <= k. *)
(* What every date of the row needs, with no bound asked of the date. *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind
 lin3xv6_link lin3e774_residue lin3xu2_core lin3xu2_seed.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3xv4_link.walkB.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation slotRead := lin3xx7_law.slotRead.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Notation gone_gen := lin3xx7_law.gone_gen.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Lemma floor_of k j : 6<=k -> j+5<=k -> 49<=rU k j.
Proof. intros K J. pose proof (lin3xw3_low.date_floor6 k j ltac:(lia) J) as F. pose proof (Nat.pow_nonzero 4 (k-5-j) ltac:(discriminate)). lia. Qed.
Lemma clear_of k j : 6<=k -> j+5<=k -> forall u,rU k j<=u -> lin3f56_lean.clearOK (rD k j) (rR k j) u.
Proof. intros K J u U. exact (lin3xw7_ready.row_clear6 k j u ltac:(lia) J U). Qed.
Section Rows.
Variables (k j:nat).
Hypothesis K : (6<=k)%nat.
Hypothesis J5 : (j+5<=k)%nat.
Let J : (j+4<=k)%nat := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Definition rowDate (m:nat) : Prop := (S (rU k j)<rM k j)%nat /\ (rM k j<=m)%nat /\ (0<wideMarker d r (m-1))%nat.
Local Open Scope Z_scope.
Theorem deep_date m : rowDate m -> (rU k j mod 2=0)%nat -> 8*X+11*Z.of_nat P+95<=y -> lin3xw4_row.underLimit P y -> exists n,lin3xw4_link.deepDate d r (rU k j) m (S j) n.
Proof.
 intros (Jm & Lm & Last) Ev Lo Hi. pose proof (floor_of k j K J5) as U12. pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. assert (X0:0<X) by (apply Z.pow_pos_nonneg;lia).
 assert (Hy:60*y<=512*X).
 { unfold lin3xw4_row.underLimit,chargeAt in Hi. pose proof (scale_pos (P-P/2)). change (scale P) with X in Hi. lia. }
 destruct (lin3xw4_row.strip_find P y Rs0 Lo Hi) as (n & N2 & On). exists n. destruct (lin3xw4_row.row_scale k j K J) as (H2 & H3).
 pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as Rd.
 assert (P2:(2*(P/2)<=P)%nat) by apply Nat.Div0.mul_div_le.
 unfold lin3xw4_link.deepDate. cbv zeta. change (lin3e570_row.rowPrice d r (rU k j)) with y.
 split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact Rd|]. split;[lia|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[lia|]. split.
 - split;[exact Ev|]. split;[exact (lin3xw4_row.landing_of P y Rs0 Lo ltac:(lia))|]. split;[exact On|]. split;[exact H2|]. split;[lia|]. split;[exact N2|].
   apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk (rU k j) (rU k j/2)%nat (le_n _) (le_n _)).
 - split;[exact Last|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (clear_of k j K J5 (S (rU k j)) ltac:(lia)).
Qed.
Local Notation deepT n m := (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.highBack P n) d r (rU k j) m).
(* The visit and the reading of the row *)
Theorem deep_row m : rowDate m -> (rU k j mod 2=0)%nat -> 8*X+11*Z.of_nat P+95<=y -> lin3xw4_row.underLimit P y -> exists n,
 lin3xw4_link.deepDate d r (rU k j) m (S j) n /\
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) m A -> A R (rU k j) z c -> lin3e729_caller.returnedRow d r (rU k j) z [] ->
   exists dst,c -[lin3r_rules.tm]->* dst /\ A (deepT n m R) m [] dst) /\
 (forall mg fr lo hi,lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> (Z.to_nat (mg-536870912)+(Pnx P+39)<=lo)%nat -> (hi+lin3f27_link.rowGrow d r (rU k j) m+4<=lin3e714_train.limit P)%nat ->
   lin3xv4_link.walkB mg P (fr,3%nat) (lin3xw4_link.deepFront (rU k j),3%nat) lo hi (lin3f27_link.rowGrow d r (rU k j) m) 1 (deepT n m)).
Proof.
 intros Rd Ev Lo Hi. destruct (deep_date m Rd Ev Lo Hi) as (n & H). exists n. split;[exact H|]. split.
 - intros A R z c Fl Wk St Rt. pose proof (lin3xw4_link.high_slot d r (rU k j) m (S j) n H) as _. pose proof (lin3xw4_link.old_intact d r (rU k j) m (S j) n H) as Old.
   destruct (lin3xw4_link.slot_deep d r (rU k j) m (S j) n H) as (js & g & b & F & Fee & _).
   pose proof H as (RA & _ & _ & Rdy & Jm & X12 & Q & _ & _ & (_ & Ld & On & H2 & N1 & _ & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
   apply (lin3xw4_visit.deep_visit (fun P=>lin3xu2_row.highBack P n) A d r (S j) (rU k j) m R z c Fl Wk ltac:(clear - Jm;lia) Rdy Q ltac:(clear - H2 N1;lia) Ld Ev ltac:(clear - X12;lia));[|rewrite F;exact Fee|exact St|exact Rt].
   exact (lin3xw4_visit.strip_walk d r (rU k j) V Rp Du Li Mk Old ltac:(lia) ltac:(lia) Ld H2 n N1 W On).
 - intros mg fr lo hi R0 R1 Q1 Q2. exact (lin3xw4_link.deep_walk d r (rU k j) m (S j) n H mg fr lo hi R0 R1 Q1 Q2).
Qed.
Theorem train_date m : rowDate m -> (rU k j mod 2=0)%nat -> lin3xw4b_row.trainPrice k j -> lin3xw4b_link.trainDate d r (rU k j) m (S j).
Proof.
 intros (Jm & Lm & Last) Ev (Hi & Lo & Dp). pose proof (floor_of k j K J5) as U12. pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. assert (X0:0<X) by (apply Z.pow_pos_nonneg;lia). pose proof (lin3w11_rows.size_pow _ Big) as Sp.
 assert (Hy:512*X<15*(12*Z.of_nat P+16+4*y)) by (unfold chargeAt in Hi;change (scale P) with X in Hi;lia).
 destruct (lin3xw4_row.row_scale k j K J) as (H2 & H3).
 pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as Rd.
 assert (P2:(2*(P/2)<=P)%nat) by apply Nat.Div0.mul_div_le. assert (P3:(P<=2*(P/2)+1)%nat) by (pose proof (Nat.div_mod_eq P 2);pose proof (Nat.mod_upper_bound P 2 ltac:(clear;lia));(clear - H H0;lia)).
 unfold lin3xw4b_link.trainDate. cbv zeta. change (lin3e570_row.rowPrice d r (rU k j)) with y.
 split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact Rd|]. split;[lia|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[lia|]. split.
 - split;[exact Ev|]. split;[exact (lin3xw4_row.landing_of P y Rs0 ltac:(lia) ltac:(lia))|]. split;[exact Hi|]. split;[exact H2|]. split;[lia|]. split;[lia|]. split;[exact Dp|].
   apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk (rU k j) (rU k j/2)%nat (le_n _) (le_n _)).
 - split;[exact Last|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (clear_of k j K J5 (S (rU k j)) ltac:(lia)).
Qed.
Local Notation trainT m := (lin3xw4_visit.deepRow (fun P=>lin3xu2_row.leanBack P (P/2-1)) d r (rU k j) m).
Theorem train_row m : rowDate m -> (rU k j mod 2=0)%nat -> lin3xw4b_row.trainPrice k j ->
 lin3xw4b_link.trainDate d r (rU k j) m (S j) /\
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) m A -> A R (rU k j) z c -> lin3e729_caller.returnedRow d r (rU k j) z [] ->
   exists dst,c -[lin3r_rules.tm]->* dst /\ A (trainT m R) m [] dst) /\
 (forall mg fr lo hi,lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> (Z.to_nat (mg-536870912)+(Pnx P+39)<=lo)%nat -> (hi+lin3f27_link.rowGrow d r (rU k j) m+4<=lin3e714_train.limit P)%nat ->
   lin3xv4_link.walkB mg P (fr,3%nat) (lin3xw4b_link.trainFront (rU k j),3%nat) lo hi (lin3f27_link.rowGrow d r (rU k j) m) 1 (trainT m)).
Proof.
 intros Rd Ev Tp. pose proof (train_date m Rd Ev Tp) as H. split;[exact H|]. split.
 - intros A R z c Fl Wk St Rt. pose proof (lin3xw4b_link.old_intact d r (rU k j) m (S j) H) as Old.
   destruct (lin3xw4b_link.slot_train d r (rU k j) m (S j) H) as (js & g & b & F & Fee & _).
   pose proof H as (RA & _ & _ & Rdy & Jm & X12 & Q & Apy & _ & (_ & Ld & Hi5 & H2 & J2 & X9 & Dp & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
   destruct (lin3xw4b_link.high_slot d r (rU k j) m (S j) H) as (a & b' & G & Sl).
   pose proof (lin3xv9_deep.deep_numbers P (dh d) y a b' G (proj1 RA) (proj1 (proj2 (lin3xu0_row.row_plain k j K J))) H2 J2 (lin3xu9_cast.fam_windowed P (dh d) y W) Sl Hi5 ltac:(pose proof (lin3h78_wide.ap_form _ (proj1 RA));pose proof (lin3w11_rows.size_pow _ (proj1 (proj1 RA)));change (scale P) with X;change (price k j) with (lin3e570_row.rowPrice d r (rU k j));(clear - Apy H0 H1 H2 J2 X9;lia)) Dp) as Nm.
   apply (lin3xw4_visit.deep_visit (fun P=>lin3xu2_row.leanBack P (P/2-1)) A d r (S j) (rU k j) m R z c Fl Wk ltac:(lia) Rdy Q ltac:(lia) Ld Ev ltac:(lia));[|rewrite F;exact Fee|exact St|exact Rt].
   pose proof (proj1 (proj1 RA)) as Big. assert (Hp:(1<=P/2)%nat) by (apply Nat.div_le_lower_bound;(clear - Big;lia)).
   refine (lin3xw4_visit.train_walk d r (rU k j) V Rp Du Li Mk Old ltac:(clear - X12;lia) ltac:(clear - Big Hp J2;lia) Ld H2 (P/2-1) ltac:(clear - Hp J2;lia) W Hi5 _).
   change (lin3e573_order.valueAt d r (rU k j) (rU k j / 2)) with (price k j). destruct (lin3xu2_core.cascadeH P (P/2-1) y) as [ws [[[q n] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
 - intros mg fr lo hi R0 R1 Q1 Q2. exact (lin3xw4b_link.train_link d r (rU k j) m (S j) H mg fr lo hi R0 R1 Q1 Q2).
Qed.
End Rows.
Section Row.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
(* what every law needs of the row *)
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Hypothesis RwD : rowDate k j m.
Hypothesis Ev : u mod 2=0.
Lemma digit_last : S u<m -> 13<=u -> lin3e716_turn.digitOK d r m.
Proof.
 intros Jm U13. destruct (lin3xu0_row.row_ready k j K J ltac:(lia)) as (V & Li & _ & _ & _ & Mk).
 destruct (next_paid k j d r u K (lin3xu0_row.row_is k j K J) ltac:(lia) (past_ceiling k j K J ltac:(lia))) as (Pd & _).
 destruct (lin3e663_drift.reached_bar d r (S u) (S u/2) (le_n _) (Z.lt_le_trans _ _ _ (lin3xy0_row.toll_ap k j K J) Pd)) as (Fo & _).
 assert (Mk1:lin3e695_turn.markedFrom d r (S u)) by (intros a b A B;refine (Mk a b ltac:(lia) _);pose proof (Nat.div_mod_eq u 2);pose proof (Nat.div_mod_eq (S u) 2);lia).
 exact (lin3e716_turn.digits_from d r (S j) (S u) V Li Mk1 Fo m ltac:(lia)).
Qed.
Lemma date13 : 49<=u. Proof. exact (floor_of k j K J5). Qed.
Lemma date_up b : (b=true -> (valueAt d r m 0<=AP P)%Z) -> rowDate k j (lim k j b).
Proof.
 intro Sv. pose proof RwD as (A & _ & D). pose proof date13 as B. split;[exact A|]. split;[unfold lim;destruct b;lia|]. exact (lim_pos k j b K J ltac:(lia) D Sv).
Qed.
(* from a law given at every last date, and the slot's reading, the state *)
Theorem law_from (S0:list run->list run) f : (y<tollL P)%Z ->
 (forall A R z c,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) m A -> A R u z c -> lin3e729_caller.returnedRow d r u z [] -> exists dst,c -[tm]->* dst /\ A (lawRow k j m S0 R) m [] dst) ->
 (forall m',rowDate k j m' -> forall mg fr lo hi,rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u m'+4<=limit P -> walkB mg P (fr,3) (f,3) lo hi (rowGrow d r u m') 1 (lawRow k j m' S0)) ->
 lin3v13_scan.guardsV d r (S u) (u/2) (m-S u) -> slotRead P (10+Z.of_nat j) f S0 -> LawF k j S0 f.
Proof.
 intros Tl Vs Wk Gd Rd. pose proof RwD as (Jm & _). pose proof date13 as U13. destruct (rok j) as (R0 & R1).
 split;[exact Jm|]. split;[lia|]. split;[exact Tl|]. split;[exact Vs|]. intros b fr lo hi Rs Lo Hi.
 destruct b;[|exact (Wk _ (date_up false ltac:(discriminate)) _ fr lo hi R0 R1 Lo Hi)].
 destruct (Rs eq_refl) as ([Sv|Sp] & Nf);[exact (Wk _ (date_up true (fun _=>Sv)) _ fr lo hi R0 R1 Lo Hi)|].
 destruct (lin3xu0_row.row_ready k j K J ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
 exact (gone_gen d r u m (proj1 (proj1 (lin3xu0_row.row_reg k j K J))) (lin3xu0_row.row_plain k j K J) Rp Li ltac:(clear - U13;lia) Jm (clear_of k j K J5 (S u) ltac:(clear;lia)) Gd Sp
  (lin3xy0_row.two_before k j K J ltac:(clear - Jm U13;lia) Sp) (digit_last Jm ltac:(clear - U13;lia)) (lin3xy0_row.toll_pos k j K J) S0 f _ fr lo hi Rd R0 R1 Nf Lo Hi).
Qed.
Local Notation slotOf back := (lin3xw4_visit.deepSlot back d (rowPrice d r u) (lin3e729_caller.returnFields d r u)).
(* ---- price at most AP *)
Definition lowRoom : Prop := u mod 4=2 \/ (150*chargeAt P (lin3xu2_core.lowered P (if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) y)<=3999*X)%Z.
Theorem law_low : (y<=AP P)%Z -> (352*X<15*chargeAt P y)%Z -> lowRoom -> exists S0 f,LawF k j S0 f.
Proof.
 intros Cap Lo Rm. set (n:=if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) in *.
 pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ Big) as Sp. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (On:lin3xu2_core.onStrip P n y).
 { assert (E1:(scale P=4*scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;(clear - Big;lia)).
   unfold n,lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (scale P) in *.
   destruct (Z.leb_spec (15*(12*Z.of_nat P+16+4*y)) (472*scale P));cbn [lin3xu2_seed.raise];rewrite ?lin3e774_residue.scaleS;replace (S (P-1)) with P by lia;lia. }
 destruct (lin3xw4_row.row_scale k j K J) as (H2 & H3).
 assert (Pn:n<=P/2 /\ P/2<=P) by (assert (1<=P/2) by (apply Nat.div_le_lower_bound;lia);assert (P/2<=P) by (apply Nat.Div0.div_le_upper_bound;lia);unfold n;destruct (Z.leb _ _);lia).
 assert (Date:forall m',rowDate k j m' -> lin3xx7_link.lowDate d r u m' (S j) n).
 { intros m' (Jm & Lm & Last). pose proof date13 as Bg. pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as Rd.
   unfold lin3xx7_link.lowDate. cbv zeta. change (rowPrice d r u) with y.
   split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
   split;[intros _;exact Rd|]. split;[lia|]. split;[lia|].
   unfold chargeAt in Lo.
   split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[lia|]. split.
   - split;[exact Ev|]. split;[exact Cap|]. split;[exact (conj On Rm)|]. split;[exact H2|]. split;[unfold n;destruct (Z.leb _ _);lia|]. split;[lia|].
     apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
   - split;[exact Last|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (clear_of k j K J5 (S u) ltac:(lia)). }
 pose proof (Date _ RwD) as H. pose proof RwD as (Jm & _). pose proof date13 as Bg.
 exists (slotOf (fun P=>lin3xu2_row.cascadeBack P n)),(lin3xw4_link.deepFront u).
 pose proof (lin3xx7_link.slot_deep d r u m (S j) n H) as Sd. pose proof (lin3xx7_link.low_slot d r u m (S j) n H) as Hs. pose proof (lin3xx7_link.row_mod d r u m (S j) n H) as X3.
 pose proof (lin3xx7_link.old_intact d r u m (S j) n H) as Old.
 pose proof H as (_ & Pl & _ & Rdy & _ & _ & Q & Yp & _ & (_ & _ & _ & _ & N1 & N2 & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct Sd as (js & g & b & F & Fee & Dr & Ff).
 apply law_from.
 - exact (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j K J)).
 - intros A R z c Fl Wk St Rt.
   apply (lin3xx7_strip.deep_visit (fun P=>lin3xu2_row.cascadeBack P n) A d r (S j) u m R z c Fl Wk ltac:(clear - Jm;lia) Rdy Q ltac:(clear - Big H3;lia) Cap Ev ltac:(clear - Bg;lia));[|rewrite F;exact Fee|exact St|exact Rt].
   exact (lin3xx7_strip.low_walk d r u V Rp Du Old ltac:(clear - Bg;lia) ltac:(clear - Big H3;lia) Cap H2 n N1 W On).
 - intros m' Dm mg fr lo hi R0 R1 Q1 Q2. exact (lin3xx7_link.low_walk_row d r u m' (S j) n (Date m' Dm) mg fr lo hi R0 R1 Q1 Q2).
 - exact (lin3xx7_link.layers d r u m (S j) n H).
 - destruct (rok j) as (R0 & R1). exists (lin3xw4_read.growD P b). split;[unfold lin3xw4_read.growD;destruct b;(clear - Big;lia)|]. split;[unfold lin3xw4_read.growD;destruct b;(clear - Big;lia)|].
   intros q s Q1 Q2 Fr. unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
   exact (lin3xx7_read.read_slot P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 N1 N2 W (Z.lt_le_incl _ _ Yp) Cap Hs On _ g b q s R0 R1 Dr Q1 Q2 Fr).
Qed.
(* ---- the strips past AP *)
Theorem law_deep : (8*X+11*Z.of_nat P+95<=y)%Z -> lin3xw4_row.underLimit P y -> exists S0 f,LawF k j S0 f.
Proof.
 intros Lo Hi. destruct (deep_row k j K J5 m RwD Ev Lo Hi) as (n & H & Vs & _).
 pose proof (lin3xw4_link.slot_deep d r u m (S j) n H) as Sd. pose proof (lin3xw4_link.high_slot d r u m (S j) n H) as Hs. pose proof (lin3xw4_link.row_mod d r u m (S j) n H) as X3.
 pose proof H as (RA & Pl & _ & _ & _ & _ & Q & _ & _ & (_ & Ld & On & H2 & N1 & N2 & W) & _). destruct Sd as (js & g & b & F & Fee & Dr & Ff).
 pose proof (proj1 (proj1 RA)) as Big.
 exists (slotOf (fun P=>lin3xu2_row.highBack P n)),(lin3xw4_link.deepFront u). apply law_from.
 - exact (proj2 (lin3xw4_link.band d r u m (S j) n H)).
 - exact Vs.
 - intros m' (D1 & D3 & D4) mg fr lo hi R0 R1 Q1 Q2. refine (lin3xw4_link.deep_walk d r u m' (S j) n _ mg fr lo hi R0 R1 Q1 Q2).
   assert (Lt':S u<m') by (clear -D1 D3;lia). pose proof (lin3xu0_row.row_ready k j K J ltac:(clear -D1;lia)) as Rd.
   destruct H as (h1 & h2 & h3 & _ & _ & h6 & h7 & h8 & h9 & h10 & _ & h12 & h13).
   exact (conj h1 (conj h2 (conj h3 (conj (fun _=>Rd) (conj Lt' (conj h6 (conj h7 (conj h8 (conj h9 (conj h10 (conj D4 (conj h12 h13)))))))))))).
 - exact (lin3xw4_link.layers d r u m (S j) n H).
 - destruct (rok j) as (R0 & R1). exists (lin3xw4_read.growD P b). split;[unfold lin3xw4_read.growD;destruct b;lia|]. split;[unfold lin3xw4_read.growD;destruct b;lia|].
   intros q s Q1 Q2 Fr. unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
   exact (lin3xw4_read.read_slot P (dh d) n y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) X3 H2 N1 N2 W Hs On _ g b q s R0 R1 Dr Q1 Q2 Fr).
Qed.
(* ---- the whole train *)
Theorem law_train : lin3xw4b_row.trainPrice k j -> exists S0 f,LawF k j S0 f.
Proof.
 intro Tp. destruct (train_row k j K J5 m RwD Ev Tp) as (H & Vs & _).
 pose proof (lin3xw4b_link.slot_train d r u m (S j) H) as Sd. pose proof (lin3xw4b_link.high_slot d r u m (S j) H) as Hs. pose proof (lin3xw4b_link.row_mod d r u m (S j) H) as X3.
 pose proof H as (RA & Pl & _ & _ & _ & _ & Q & _ & _ & (_ & Ld & Hi5 & H2 & J2 & X9 & Dp & W) & _). destruct Sd as (js & g & b & F & Fee & Dr & Ff).
 pose proof (proj1 (proj1 RA)) as Big.
 exists (slotOf (fun P=>lin3xu2_row.leanBack P (P/2-1))),(lin3xw4b_link.trainFront u). apply law_from.
 - exact (proj2 (lin3xw4b_link.band d r u m (S j) H)).
 - exact Vs.
 - intros m' Dm mg fr lo hi R0 R1 Q1 Q2. exact (proj2 (proj2 (train_row k j K J5 m' Dm Ev Tp)) mg fr lo hi R0 R1 Q1 Q2).
 - exact (lin3xw4b_link.layers d r u m (S j) H).
 - destruct (rok j) as (R0 & R1). exists (lin3xw4b_read.growT P b). split;[unfold lin3xw4b_read.growT;destruct b;lia|]. split;[unfold lin3xw4b_read.growT;destruct b;lia|].
   intros q s Q1 Q2 Fr. unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F,<-Ff.
   assert (Y0:(0<=y)%Z) by (pose proof (lin3xw4b_link.band d r u m (S j) H) as (B1 & _);pose proof (lin3h78_wide.ap_form _ (proj1 RA));pose proof (lin3w11_rows.size_pow _ Big);change (rowPrice d r u) with y in B1;lia).
   exact (lin3xw4b_read.train_slot P (dh d) y (proj1 RA) (proj1 (proj2 RA)) (proj1 (proj2 Pl)) H2 J2 W Hs Hi5 (conj Y0 X9) Dp _ g b q s R0 R1 Dr Q1 Q2 Fr).
Qed.
End Row.
(* ---- an odd date from AP on *)
Theorem law_lean k j : 6<=k -> j+5<=k -> rowDate k j (rM k j) -> rU k j mod 2=1 -> (AP (dP (rD k j))<price k j)%Z -> (100*price k j<=1066*4^Z.of_nat (dP (rD k j)))%Z ->
 exists S0 f,LawF k j S0 f /\ f=lin3xv4_link.leanFront (rU k j).
Proof.
 intros K J5 RwD Od Lo Hi. assert (J:j+4<=k) by lia. pose proof (floor_of k j K J5) as Bg. set (d:=rD k j) in *. set (r:=rR k j) in *. set (u:=rU k j) in *. set (m:=rM k j) in *. set (P:=dP d) in *.
 pose proof RwD as (Jm & _ & Last). change (S u<m) in Jm. change (49<=u) in Bg.
 pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ (proj1 Rs0)) as Sp.
 assert (Date:forall m',m<=m' -> 0<wideMarker d r (m'-1) -> lin3xv4_link.leanDate d r u m' (S j)).
 { intros m' Lm L1. unfold lin3xv4_link.leanDate. cbv zeta. change (rowPrice d r u) with (price k j).
   split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[unfold d;rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
   split;[intros _;exact (lin3xu0_row.row_ready k j K J ltac:(change (u<m);lia))|]. split;[lia|]. split;[lia|].
   split;[refine (lin3xu0_row.over_quarter k j _ K J _);unfold P,d in *;lia|]. split;[exact Lo|]. split;[exact Hi|]. split;[intro E;exfalso;clear -Od E;lia|]. split;[exact L1|].
   split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (clear_of k j K J5 (S u) ltac:(lia)). }
 pose proof (Date m (le_n _) Last) as H. pose proof (lin3xv4_link.band _ _ _ _ _ H) as Bd. destruct (rok j) as (R0 & R1).
 exists (lin3xv4_visit.leanSlot d (rowPrice d r u) (lin3e729_caller.returnFields d r u)),(lin3xv4_link.leanFront u). split;[|reflexivity].
 split;[exact Jm|]. split;[change (13<=u);lia|]. split;[exact (proj2 Bd)|]. split.
 - intros A R z c Fl Wk St Rt. pose proof H as (_ & _ & _ & Rdy & _ & _ & Q & _).
   exact (lin3xv4_visit.lean_visit A d r (S j) u m R z c Fl Wk ltac:(lia) Rdy Q Bd (lin3xv4_link.even_over _ _ _ _ _ H) ltac:(lia) St Rt).
 - intros b fr lo hi Rs Q1 Q2. fold d r u in Q1,Q2|-*.
   assert (Sv:forall m',m<=m' -> 0<wideMarker d r (m'-1) -> hi+rowGrow d r u m'+4<=limit P -> walkB (10+Z.of_nat j)%Z P (fr,3) (lin3xv4_link.leanFront u,3) lo hi (rowGrow d r u m') 1 (lin3xv4_visit.leanRow d r u m')).
   { intros m' Lm L1 Q3. exact (lin3xv4_link.lean_walk d r u m' (S j) (Date m' Lm L1) _ fr lo hi R0 R1 Q1 Q3). }
   destruct b;[|exact (Sv m (le_n _) Last Q2)]. destruct (Rs eq_refl) as ([Zr|Gn] & Nf).
   + apply (Sv (S m) ltac:(lia));[|exact Q2]. replace (S m-1) with m by lia. exact (saved_pos k j m K J ltac:(lia) Zr).
   + exact (lin3xy0_link.lean_gone d r u m (S j) H Gn (lin3xy0_row.two_before k j K J ltac:(fold m;lia) Gn) (lin3xy0_row.digits_at k j K J ltac:(fold u m;lia) Lo) _ fr lo hi R0 R1 Nf Q1 Q2).
Qed.
End lin3xy4_law.

Module lin3xy4_cell.
(* The collision cell at any row: date 0 mod 4, 399.9 X < 15 A <= 472 X.
     The older word does not fit behind the short one as it does below; the next register reads the slot on a rung of its ladder (lin3xw8b_read.read_coll7) or with room to spare (read_drop7).
     rest_thin : the rest of the fee is never in the thin set lin3xw8b_num.thin7, by the 2-adic value of the row's prices (lin3xy4_adic, lin3xy4_rest);
     law_cell  : so the row is a lin3xx7_law.LawF with front FV. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition cellDate d r (x m i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x m /\ S x<m /\ 12<=x /\
 (dM d<y)%Z /\ (0<y)%Z /\ (100*y<=1066*X)%Z /\
 (x mod 2=0 /\ (y<=AP P)%Z /\ (lin3xu2_core.onStrip P 0 y /\ x mod 4=0) /\ 2<=dh d /\ dh d+0<P /\ 0<=P/2 /\ lin3xu2_seed.windowed P (dh d) y) /\
 0<wideMarker d r (m-1) /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition stripRow (d:ldat) (y:Z) (x:nat) : Prop := let P:=dP d in x mod 2=0 /\ (y<=AP P)%Z /\ (lin3xu2_core.onStrip P 0 y /\ x mod 4=0) /\ 2<=dh d /\ dh d+0<P /\ 0<=P/2 /\ lin3xu2_seed.windowed P (dh d) y.
Section Cell.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis H : cellDate d r x m i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma even : lin3xw4_even.evenRow d r x i.
Proof.
 destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & _ & A12 & _).
 assert (Y0:(0<=y)%Z) by (cbv zeta in A8;lia).
 exact (conj A1 (conj A2 (conj A3 (conj (fun _=>A4 ltac:(lia)) (conj A6 (conj A7 (conj Y0 (conj A9 (conj (proj1 A10) A12))))))))).
Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2).
Proof. exact (lin3xw4_even.old_intact d r x i even). Qed.
Lemma strip : stripRow d y x.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A & _). exact A. Qed.
Lemma row_mod : (y mod 4=3)%Z.
Proof. exact (lin3xw4_even.row_mod d r x i even). Qed.
(* the slot at date t + 3 : the fee, the older word, and that the visit is paid *)
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
Local Notation fee := (lin3e271_full.train_cost P (lin3e570_row.rowPrice d r (S t)) (lin3e570_row.rowPrice d r (S (S t)))).
Theorem slot_cell : x=t+3 -> exists j gf,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some fee,Some gf) /\ lin3e776_enough.enoughSlot P fee /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3.
Proof. exact (lin3xw4_even.fee_third d r x i even). Qed.
End Cell.
Lemma rest_div D xx y b c p cc w : (D | xx)%Z -> (D | b-cc)%Z -> (D | c-cc)%Z -> (D | 3*cc+w)%Z -> (D | 3*(1024*(xx*xx)-128*xx*(y-b)-32*xx+b+4*c+9*p+14)+(5*w-27*p-42))%Z.
Proof.
 intros Vx Db Dc Fx. replace (3*(1024*(xx*xx)-128*xx*(y-b)-32*xx+b+4*c+9*p+14)+(5*w-27*p-42))%Z with (xx*(3*(1024*xx-128*(y-b)-32))+3*(b-cc)+12*(c-cc)+5*(3*cc+w))%Z by ring.
 apply Z.divide_add_r;[apply Z.divide_add_r;[apply Z.divide_add_r|]|];[apply Z.divide_mul_l;exact Vx|apply Z.divide_mul_r;exact Db|apply Z.divide_mul_r;exact Dc|apply Z.divide_mul_r;exact Fx].
Qed.
(* The thin sets hold no row of level k, row j: a0 = k + j + 6, V = 16 a0; b, c the two paid prices of the slot, y the row's price *)
Lemma room_pk k j : 6<=k -> j+4<=k -> (16*(Z.of_nat k+Z.of_nat j+6)<=lin3e83_law.pK k)%Z.
Proof.
 intros K J.
 pose proof (lin3xy4_adic.size_at k 0 ltac:(lia)) as Pu. change (4^Z.of_nat 0)%Z with 1%Z in Pu. change (lin3e38_lvl.PL k 0) with (lin3e35_kap.PK k) in Pu.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 assert (G:forall q,(50*(Z.of_nat q+6)<=4^(Z.of_nat q+6))%Z).
 { induction q as [|q IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat q)+6)%Z with (Z.succ (Z.of_nat q+6)) by lia. rewrite Z.pow_succ_r by lia. lia. }
 specialize (G (k-6)). replace (Z.of_nat (k-6)+6)%Z with (Z.of_nat k) in G by lia. lia.
Qed.
Lemma need_at P : lin3e42_fast.RegA P -> lin3xw8_pick.needR P=(8*Z.of_N (lin3b1_jump.LpN (2*P+2))-6*Z.of_nat P-4)%Z.
Proof.
 intros (Rg & Ch & _).
 pose proof (lin3xu3_num.need_form P Rg Ch) as N. pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E.
 replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P))%Z in E by lia. rewrite !Z.pow_add_r in E by lia. change (4^3)%Z with 64%Z in E.
 unfold lin3xw8_pick.needR. unfold lin3e774_residue.scale in N. lia.
Qed.
Section Thin.
Variables (k j P:nat) (y b c:Z).
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Hypothesis Ep : P=lin3e38_lvl.PL k (S (S j)).
(* two powers: V = 16 (k + j + 6) *)
Local Notation a0 := (Z.of_nat k+Z.of_nat j+6)%Z.
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation Cc := (lin3e39_inst.cT k (S j)).
Local Notation Kc := (5*lin3xy4_adic.Wd k (S j)-27*Z.of_nat P-42)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma thin_size : (12*lin3xw8b_num.thinF P+4*Kc+5000<2^(16*a0))%Z.
Proof.
 pose proof (lin3xy4_adic.wd_cone k K (S j)) as (_ & _ & W2 & P0). rewrite <-Ep in W2,P0. pose proof (lin3xy4_adic.size_top k (S (S j)) ltac:(lia)) as Tp. rewrite <-Ep in Tp. set (p:=Z.of_nat P) in *.
 assert (Lm:Z.of_nat (lin3e714_train.limit P)=((4*p+16)^2)%Z) by (unfold lin3e714_train.limit,p;rewrite Nat2Z.inj_pow;lia).
 unfold lin3xw8b_num.thinF. rewrite Lm.
 assert (Pp:(1000*p<=p*p)%Z) by (apply Z.mul_le_mono_nonneg_r;lia). assert (S1:((4*p+16)^2+2<=17*p^2)%Z) by lia.
 assert (S2:(((4*p+16)^2+2)^4<=(17*p^2)^4)%Z) by (apply Z.pow_le_mono_l;split;[pose proof (Z.pow_nonneg (4*p+16) 2 ltac:(lia));lia|exact S1]).
 assert (E8:((17*p^2)^4=83521*p^8)%Z) by ring.
 assert (U8:(p*p<=p^8)%Z) by (replace (p^8)%Z with (p*p*p^6)%Z by ring;assert (1<=p^6)%Z by (change 1%Z with (1^6)%Z;apply Z.pow_le_mono_l;lia);rewrite <-(Z.mul_1_r (p*p)) at 1;apply Z.mul_le_mono_nonneg_l;lia).
 assert (P8:(p^8<=2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)))%Z).
 { clear - Tp P0. set (e:=(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)%Z) in *. assert (E0:(0<=e)%Z) by (unfold e;lia). clearbody e. rewrite (Z.mul_comm 8),(Z.pow_mul_r 2 e 8 E0 ltac:(discriminate)). apply Z.pow_le_mono_l. split;[clear - P0;lia|exact Tp]. }
 assert (Tw:(2^(16*a0)=2^32*2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)))%Z) by (clear;rewrite <-Z.pow_add_r by lia;f_equal;lia).
 assert (M8:(1000*1000<=p*p)%Z) by (clear - P0;apply Z.mul_le_mono_nonneg;lia).
 rewrite Tw. rewrite E8 in S2. revert S2 U8 P8 M8 W2. clear. change (2^32)%Z with 4294967296%Z.
 generalize (((4*p+16)^2+2)^4)%Z (p^8)%Z (2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)))%Z (p*p)%Z. intros e1 e2 e3 e4. subst p. pose proof (Nat2Z.is_nonneg P). intros. lia.
Qed.
Lemma thin_nums : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z ->
 (0<Kc /\ (exists m,13<=m /\ Kc-18*Z.of_nat P-20=3*m+1) /\ 0<=8*a0 /\ 2*(8*a0)<=2*Z.of_nat P+5 /\ (2^(2*(8*a0)) | 3*g1+Kc) /\ 12*lin3xw8b_num.thinF P+4*Kc+5000<2^(2*(8*a0)))%Z.
Proof.
 intros (Db & Dc). pose proof (lin3xy4_adic.wd_cone k K (S j)) as ((w & W0 & Ew) & W1 & W2 & P0). rewrite <-Ep in W1,W2,P0. pose proof (room_pk k j K J) as R.
 assert (Pk:(lin3e35_kap.PK k<=P)%nat) by (rewrite Ep;change (lin3e38_lvl.PL k (S (S j))) with (Pnx (lin3e38_lvl.PL k (S j)));clear;induction j as [|i IH];[cbn;unfold Pnx;lia|change (lin3e38_lvl.PL k (S (S i))) with (Pnx (lin3e38_lvl.PL k (S i)));unfold Pnx in *;lia]).
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 pose proof (lin3xy4_adic.wd_fix k (16*a0) K ltac:(lia) ltac:(lia) (S j)) as Fx.
 split;[|split;[exists (5*w-15*Z.of_nat P-21)%Z;(clear - Db Dc Ep Ew Fx K P0 W1;lia)|split;[(clear - Db Dc Fx K;lia)|split;[(clear - Db Dc Fx P0 PKz Pk R;lia)|split;[|replace (2*(8*a0))%Z with (16*a0)%Z by ring;exact thin_size]]]]].
 - lia.
 - replace (2*(8*a0))%Z with (16*a0)%Z by ring. unfold lin3xy4_rest.restForm.
   assert (Vx:(2^(16*a0) | X)%Z) by (rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   exact (rest_div _ _ _ _ _ _ _ _ Vx Db Dc Fx).
Qed.
Theorem thin_none : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z -> lin3e42_fast.RegA P -> (0<g1)%Z -> ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof.
 intros D RA Pos. destruct (thin_nums D) as (A1 & A2 & A3 & A4 & A5 & A6). exact (lin3xy4_rest.thin7_none P Kc (8*a0) g1 A1 A2 A3 A4 A5 Pos (need_at P RA) A6).
Qed.
End Thin.
(* The collision cell of any even row on its strip, date t + 3: the price band, and the rest of the fee outside the thin set *)
Section Any.
Variables (d:ldat) (r:Z) (u i:nat).
Hypothesis E : lin3xw4_even.evenRow d r u i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Hypothesis L : stripRow d y u.
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Let RA : lin3e42_fast.RegA P := proj1 E.
Let Pl : lin3e725_tag.plainRow d r := proj1 (proj2 E).
Lemma low_even : exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof. destruct L as (_ & Ld & _ & H2 & J & _). exact (lin3xw4_even.low_slot d r u i E ltac:(lia) Ld). Qed.
Lemma early_even a : 1<=a<u -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a).
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 E)))))))) a). Qed.
Lemma y_even : (0<=y)%Z. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 E))))))). Qed.
Hypothesis Ph : u=t+3.
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Lemma rest_even : (exists v,lin3xu2_core.cascade P 0 y=(nil,(P,P,lin3e775_seed.lowStart P y,v))) /\
 g1=(Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))%Z /\ (0<g1)%Z.
Proof.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 E))))) as U. pose proof (proj1 (proj2 Pl)) as D4.
 assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 exact (lin3xy4_rest.rest_form P y b c RA D4 (proj1 (early_even (S t) ltac:(lia))) (proj1 (early_even (S (S t)) ltac:(lia))) y_even ltac:(lia) Hi).
Qed.
Hypothesis Thin : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Local Notation fee := (lin3e271_full.train_cost P b c).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)).
Lemma pick_even : lin3xw8b_num.room7 P (Z.to_N g1) 1 \/ lin3xw8b_num.rung_takes P (Z.to_N g1).
Proof.
 pose proof rest_even as ((v & Ec) & Eg & Pos). pose proof (proj1 (proj2 (proj2 (proj2 (proj2 E))))) as U. pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (early_even (S t) ltac:(lia)) as Yb. pose proof (early_even (S (S t)) ltac:(lia)) as Zb.
 pose proof (lin3e724_tok.gold P _ _ RA D4 Yb Zb) as (_ & Fr). pose proof (lin3e722_place.good_fee P _ _ RA D4 Yb Zb) as (Fu & _). change (Z.to_N _) with fee in Fu. change (lin3e271_full.train_cost P _ _) with fee in Fr.
 pose proof low_even as Sl. pose proof (lin3xw4_even.row_mod d r u i E) as X3. pose proof L as (_ & Ld & (On & _) & H2 & J1 & J2 & W).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W y_even Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
 replace (P+(P-P)) with P in Cb,C4 by (clear;lia). pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. pose proof (need_at P RA) as Ne.
 assert (Md:exists zz,Z.of_nat P=(4*zz)%Z). { apply Nat.Lcm0.mod_divide in D4. destruct D4 as [zz Ez]. exists (Z.of_nat zz). clear - Ez;lia. }
 destruct (lin3xw8b_num.pick7 P (Z.to_N g1) ltac:(lia) Ne) as [T|R].
 - intros _. rewrite Z2N.id by (clear - Pos;lia). destruct Md as (zz & Md). rewrite Eg. clear - Fr C4 Ne Md. lia.
 - rewrite Z2N.id by (clear - Pos;lia). lia.
 - exfalso. exact (Thin T).
 - exact R.
Qed.
Theorem read_even mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg lin3f27_link.FV slot.
Proof.
 intros R0 R1. exists (4*P+13). split;[lia|]. split;[lia|]. intros q s Q1 Q2 Fr.
  destruct (lin3xw4_even.fee_third d r u i E Ph) as (js & gf & F & _ & Pb & Rb). unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 pose proof rest_even as ((v & Ec) & Eg & Pos). pose proof (proj1 (proj2 (proj2 (proj2 (proj2 E))))) as U. pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof low_even as Sl. pose proof (lin3xw4_even.row_mod d r u i E) as X3. pose proof L as (_ & Ld & (On & _) & H2 & J1 & J2 & W).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W y_even Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & All & Tk & T0 & _).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct pick_even as [Rm|(w & Wh & CB & Eb)].
 - rewrite Gg in Rm.
   destruct (lin3xw8b_read.read_drop7 1 mg P (Z.to_N (v-2)) nil (2*P+2) _ _ 1 q s (le_n _) ltac:(clear - Big;lia) R0 R1 ltac:(constructor;[exact Hm|constructor]) Tk T0 eq_refl ltac:(cbn [length];(clear;lia)) Rm Q1 Q2 Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;(clear - R1;lia)).
   destruct (lin3xu3_core.lone_word (mg+1) P 0 (q+2*P+6+1) e1 gf ltac:(clear;lia) R ltac:(clear - Big;lia) D4 (proj1 (proj2 RA)) ltac:(clear - Big Pos Q1;lia) ltac:(clear - Big Pos Q2;lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
   + replace (q+(4*P+13)) with (q+2*P+6+1+0+(2*P+3)+3) by (clear;lia). exact End.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (S (2*P+2)) by (clear;lia).
     cbn [List.app] in D1. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - rewrite Gg in CB,Eb. rewrite <-(N2Z.inj_mul 6) in Wh.
   destruct (lin3xw8b_read.read_coll7 1 mg P (Z.to_N (v-2)) (Z.to_N (lin3e775_walk.shortToken P P (lin3e775_seed.lowStart P y)-2)) _ gf w q s (le_n _) ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Wh CB Eb Pb Rb Q1 Q2 Fr) as (o & l & e & S1 & Me & D1).
   exists o,l,e. split;[exact S1|]. split.
   + unfold lin3i42_link.stateG. cbn [fst snd lin3f27_link.fK lin3h97_link.sH]. replace (q+(4*P+13)) with (q+4*P+13) by lia. exact Me.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia. exact (D1 T).
Qed.
End Any.
Section Row.
Variables (k j:nat).
Hypothesis K : 6<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (lin3xu0_row.rD k j).
Local Notation r := (lin3xu0_row.rR k j).
Local Notation u := (lin3xu0_row.rU k j).
Local Notation m := (lin3xu0_row.rM k j).
Local Notation P := (dP (lin3xu0_row.rD k j)).
Local Notation y := (lin3e570_row.rowPrice (lin3xu0_row.rD k j) (lin3xu0_row.rR k j) (lin3xu0_row.rU k j)).
Local Notation X := (4^Z.of_nat (dP (lin3xu0_row.rD k j)))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength (lin3xu0_row.rU k j))).
Local Notation b := (lin3e570_row.rowPrice (lin3xu0_row.rD k j) (lin3xu0_row.rR k j) (S t)).
Local Notation c := (lin3e570_row.rowPrice (lin3xu0_row.rD k j) (lin3xu0_row.rR k j) (S (S t))).
Local Notation Cc := (lin3e39_inst.cT k (S j)).
Hypothesis Ph : u=t+3.
Local Notation a0 := (Z.of_nat k+Z.of_nat j+6)%Z.
Lemma dates_far : (a0<=2^Z.of_nat (S j)*Z.of_nat (S t-S t/2))%Z /\ (a0<=2^Z.of_nat (S j)*Z.of_nat (S (S t)-S (S t)/2))%Z.
Proof.
 pose proof (lin3xw7_ready.floor52_6 k j ltac:(lia) J5) as F.
 assert (D1:23*4^(k-5-j)<=S t-S t/2 /\ 23*4^(k-5-j)<=S (S t)-S (S t)/2).
 { pose proof (Nat.pow_nonzero 4 (k-5-j) ltac:(discriminate)). pose proof (Nat.div_mod_eq (S t) 2). pose proof (Nat.div_mod_eq (S (S t)) 2). lia. }
 set (a:=k-5-j) in *.
 assert (G:(a0<=2^Z.of_nat (S j)*(23*Z.of_nat (4^a)))%Z).
 { assert (E1:(Z.of_nat j+1<=2^Z.of_nat j)%Z) by (pose proof (Z.pow_gt_lin_r 2 (Z.of_nat j) ltac:(lia) ltac:(lia));lia).
   assert (E2:a+1<=4^a) by (pose proof (Nat.pow_gt_lin_r 4 a ltac:(lia));lia). assert (Ek:k=a+5+j) by lia.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (E3:(1*Z.of_nat (4^a)<=2^Z.of_nat j*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (E4:(2^Z.of_nat j*1<=2^Z.of_nat j*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
 assert (Tj:(0<=2^Z.of_nat (S j))%Z) by (apply Z.pow_nonneg;lia).
 split;(eapply Z.le_trans;[exact G|]);apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma price_adic : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z.
Proof.
 pose proof dates_far as (D1 & D2). pose proof (room_pk k j K J) as R.
 split;[refine (lin3xy4_adic.row_two_adic k j (S t) (S t/2) a0 (16*a0) K J _ _ R _)|refine (lin3xy4_adic.row_two_adic k j (S (S t)) (S (S t)/2) a0 (16*a0) K J _ _ R _)];try (apply Nat.Div0.div_le_upper_bound;lia);lia.
Qed.
Lemma size_eq : P=lin3e38_lvl.PL k (S (S j)). Proof. exact (lin3xu0_row.row_size k j K J). Qed.
Lemma early_at a : 1<=a<u -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a).
Proof. intro A. exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A). Qed.
Hypothesis Y0 : (0<=y)%Z.
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma u_far : 49<=u. Proof. exact (lin3xy4_law.floor_of k j K J5). Qed.
Lemma rest_at : (exists v,lin3xu2_core.cascade P 0 y=(nil,(P,P,lin3e775_seed.lowStart P y,v))) /\
 g1=(Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))%Z /\ (0<g1)%Z.
Proof.
 pose proof u_far as U. pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 (proj2 (lin3xu0_row.row_plain k j K J))) as D4.
 assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 exact (lin3xy4_rest.rest_form P y b c RA D4 (proj1 (early_at (S t) ltac:(lia))) (proj1 (early_at (S (S t)) ltac:(lia))) Y0 ltac:(lia) Hi).
Qed.
(* The thin set holds no row *)
Theorem rest_thin : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof. exact (thin_none k j P y b c K J size_eq price_adic (lin3xu0_row.row_reg k j K J) (proj2 (proj2 rest_at))). Qed.
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)).
Hypothesis Jm : S u<m.
Hypothesis Ev : u mod 2=0.
Hypothesis M4 : u mod 4=0.
Hypothesis Last : 0<wideMarker d r (m-1).
Lemma cap_at : (y<=AP P)%Z.
Proof.
 pose proof (lin3xu0_row.row_reg k j K J) as (Rg & _). pose proof (lin3h78_wide.ap_form _ Rg) as Ap. pose proof (lin3w11_rows.size_pow _ (proj1 Rg)) as Sp. lia.
Qed.
Lemma on_strip : lin3xu2_core.onStrip P 0 y.
Proof.
 pose proof (lin3xu0_row.row_reg k j K J) as (Rg & _). pose proof (proj1 Rg) as Big. pose proof (lin3w11_rows.size_pow _ Big) as Sp.
 assert (E1:(lin3e774_residue.scale P=4*lin3e774_residue.scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
 unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart,lin3e772_index.chargeAt in *. cbn [lin3xu2_seed.raise]. rewrite !lin3e774_residue.scaleS. replace (S (P-1)) with P by lia.
 change X with (lin3e774_residue.scale P) in *. lia.
Qed.
Lemma cell_date : cellDate d r u m (S j).
Proof.
 pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rg. pose proof (proj1 Rg) as Big. pose proof u_far as U. pose proof (lin3w11_rows.size_pow _ Big) as Sp.
 destruct (lin3xw4_row.row_scale k j K J) as (H2 & H3). pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as Rd. pose proof cap_at as Cap. pose proof (lin3h78_wide.ap_form _ Rg) as Ap.
 unfold cellDate. cbv zeta. split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact Rd|]. split;[exact Jm|]. split;[lia|]. split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[lia|]. split.
 - split;[exact Ev|]. split;[exact Cap|]. split;[exact (conj on_strip M4)|]. split;[exact H2|]. split;[lia|]. split;[lia|].
   apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
 - split;[exact Last|]. split;[exact early_at|]. exact (lin3xy4_law.clear_of k j K J5 (S u) ltac:(lia)).
Qed.
Theorem cell_read mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg lin3f27_link.FV slot.
Proof. exact (read_even d r u (S j) (even d r u m (S j) cell_date) (strip d r u m (S j) cell_date) Ph Lo Hi rest_thin mg). Qed.
(* The row's law *)
Theorem law_cell : lin3xx7_law.LawF k j slot lin3f27_link.FV.
Proof.
 pose proof cell_date as H. pose proof u_far as U. pose proof cap_at as Cap. pose proof (old_intact d r u m (S j) H) as Old. pose proof (row_mod d r u m (S j) H) as X3.
 destruct (slot_cell d r u m (S j) H Ph) as (js & gf & F & Fee & _).
 pose proof H as (RA & Pl & _ & Rdy & _ & _ & Q & Yp & _ & (_ & _ & (On & _) & H2 & N1 & N2 & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 pose proof (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j K J)) as Tl.
 assert (RwD:lin3xy4_law.rowDate k j m) by (split;[exact Jm|split;[apply le_n|exact Last]]).
 destruct (lin3xv6_kind.next_paid k j _ _ u K (lin3xu0_row.row_is k j K J) ltac:(lia) (lin3xv6_kind.past_ceiling k j K J ltac:(lia))) as (Pd & Ma).
 assert (Gd:forall m',lin3xy4_law.rowDate k j m' -> lin3h97_row.rowOK d r (S u) /\ lin3v13_scan.guardsV d r (S u) (u/2) (m'-S u)).
 { intros m' (_ & Lm & La). assert (Er:lin3xu0_walk.evenRow d r u m') by (split;[exact Ev|split;[(clear - Jm Lm;lia)|split;[(clear - U;lia)|split;[exact Cap|split;[exact Tl|split;[exact Pd|split;[exact Ma|exact La]]]]]]]).
   destruct (lin3xu0_walk.even_form k j m' K J ltac:(clear - Jm;lia) Er (lin3xy4_law.clear_of k j K J5 (S u) ltac:(clear;lia))) as (Ok & Gd & _).
   rewrite (lin3xd7_spent.half_evenS u Ev) in Gd. exact (conj Ok (lin3v13_scan.guards_V _ _ _ _ _ Gd)). }
 destruct (lin3xv6_link.rok j) as (R0 & R1).
 apply (lin3xy4_law.law_from k j K J5 RwD Ev slot lin3f27_link.FV Tl).
 - intros A R z c0 Fl Wk St Rt.
   apply (lin3xx7_strip.deep_visit (fun P0=>lin3xu2_row.cascadeBack P0 0) A d r (S j) u m R z c0 Fl Wk ltac:(clear - Jm;lia) Rdy Q ltac:(clear - H2 N1;lia) Cap Ev ltac:(clear - U;lia));[|rewrite F;exact Fee|exact St|exact Rt].
   exact (lin3xx7_strip.low_walk d r u V Rp Du Old ltac:(clear - U;lia) ltac:(clear - H2 N1;lia) Cap H2 0 N1 W On).
 - intros m' Dm mg fr lo hi Q0 Q1 Lo' Hi'. destruct (Gd m' Dm) as (Ok & G). destruct Dm as (_ & Lm & La).
   exact (lin3xy4_walk.saved_gen d r u m' (proj1 (proj1 RA)) Pl Ok ltac:(lia) La G slot lin3f27_link.FV mg fr lo hi (cell_read mg Q0 Q1) Q0 Q1 Lo' Hi').
 - exact (proj2 (Gd m RwD)).
 - exact (cell_read _ R0 R1).
Qed.
End Row.
End lin3xy4_cell.

Module lin3xz4_num.
(* A row is never priced near its toll.  Row j of level k, j + 5 <= k (deck rD k j, date rU k j, price k j), floor fr k j = 8 (k + j) + 80:
     row_floor     : lin3xx3_fit.floorOK P (fr k j): 4^fr is above the cost of every register the walk meets;
     row_far       : 3 price + (Wd - 9 P - 20) = 3 toll modulo 2^(16 (k + j + 10)) and is not equal (modulo 3), so the distance |toll - price| is above 8 LpN fr;
     row_under     : price < toll gives price + 8 LpN fr <= toll. *)
Import lin3e41_tow lin3e20_zone lin3xv6_link.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation LpN := lin3b1_jump.LpN.
Definition fr (k j:nat) : nat := 8*(k+j)+80.
Lemma div_gap (D z:Z) : (0<D)%Z -> (D | z)%Z -> z<>0%Z -> (D<=Z.abs z)%Z.
Proof. intros P (q & ->) N. rewrite Z.abs_mul,(Z.abs_eq D) by lia. assert (q<>0)%Z by (intros ->;lia). assert (1<=Z.abs q)%Z by lia. nia. Qed.
Section Row.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation u := (rU k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (lin3e570_row.rowPrice (rD k j) (rR k j) (rU k j)).
Local Notation a0 := (Z.of_nat k+Z.of_nat j+11)%Z.
Local Notation Ww := (lin3xy4_adic.Wd k (S j)).
Lemma size_eq : P=lin3e38_lvl.PL k (S (S j)). Proof. exact (lin3xu0_row.row_size k j K J). Qed.
Lemma row_big : (100*(Z.of_nat k+Z.of_nat j)<=Z.of_nat P)%Z.
Proof.
 rewrite size_eq. pose proof (lin3xy4_adic.size_at k (S (S j)) ltac:(lia)) as E.
 assert (G:forall q,(50*(Z.of_nat q+6)<=4^(Z.of_nat q+6))%Z).
 { induction q as [|q IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat q)+6)%Z with (Z.succ (Z.of_nat q+6)) by (clear;lia). rewrite Z.pow_succ_r by lia. lia. }
 specialize (G (k-6)). replace (Z.of_nat (k-6)+6)%Z with (Z.of_nat k) in G by lia.
 assert (F:(16<=4^Z.of_nat (S (S j)))%Z) by (change 16%Z with (4^2)%Z;apply Z.pow_le_mono_r;lia).
 assert (M:(16*(46*4^Z.of_nat k-8)<=4^Z.of_nat (S (S j))*(46*4^Z.of_nat k-8))%Z) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma room_pk : (16*a0<=lin3e83_law.pK k)%Z.
Proof.
 pose proof (lin3xy4_adic.size_at k 0 ltac:(lia)) as Pu. change (4^Z.of_nat 0)%Z with 1%Z in Pu. change (lin3e38_lvl.PL k 0) with (lin3e35_kap.PK k) in Pu.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 assert (G:forall q,(50*(Z.of_nat q+6)<=4^(Z.of_nat q+6))%Z).
 { induction q as [|q IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat q)+6)%Z with (Z.succ (Z.of_nat q+6)) by lia. rewrite Z.pow_succ_r by lia. lia. }
 specialize (G (k-6)). replace (Z.of_nat (k-6)+6)%Z with (Z.of_nat k) in G by lia. lia.
Qed.
Lemma date_far : (a0<=2^Z.of_nat (S j)*Z.of_nat (u-u/2))%Z.
Proof.
 pose proof (lin3xw7_ready.floor52_6 k j ltac:(lia) J5) as F.
 assert (D1:23*4^(k-5-j)<=u-u/2) by (pose proof (Nat.pow_nonzero 4 (k-5-j) ltac:(discriminate));pose proof (Nat.div_mod_eq u 2);lia).
 set (a:=k-5-j) in *.
 assert (G:(a0<=2^Z.of_nat (S j)*(23*Z.of_nat (4^a)))%Z).
 { assert (E1:(Z.of_nat j+1<=2^Z.of_nat j)%Z) by (pose proof (Z.pow_gt_lin_r 2 (Z.of_nat j) ltac:(lia) ltac:(lia));lia).
   assert (E2:a+1<=4^a) by (pose proof (Nat.pow_gt_lin_r 4 a ltac:(lia));lia). assert (Ek:k=a+5+j) by lia.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (E3:(1*Z.of_nat (4^a)<=2^Z.of_nat j*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (E4:(2^Z.of_nat j*1<=2^Z.of_nat j*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
 assert (Tj:(0<=2^Z.of_nat (S j))%Z) by (apply Z.pow_nonneg;lia).
 eapply Z.le_trans;[exact G|]. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma price_adic : (2^(16*a0) | y-lin3e39_inst.cT k (S j))%Z.
Proof.
 pose proof date_far as D1. pose proof room_pk as R. pose proof (Nat.Div0.mul_div_le u 2) as H2.
 refine (lin3xy4_adic.row_two_adic k j u (u/2) a0 (16*a0) K J _ _ R _);lia.
Qed.
Lemma cone : (exists w,0<=w /\ Ww=3*w)%Z /\ (19*Z.of_nat P<=Ww)%Z /\ (Ww<=Z.of_nat P*Z.of_nat P)%Z /\ (1000<=Z.of_nat P)%Z.
Proof. rewrite size_eq. exact (lin3xy4_adic.wd_cone k K (S j)). Qed.
Theorem row_floor : lin3xx3_fit.floorOK P (fr k j).
Proof.
 pose proof cone as (_ & _ & _ & P0). pose proof row_big as RB. pose proof (lin3xy4_adic.size_top k (S (S j)) ltac:(lia)) as Tp. rewrite <-size_eq in Tp.
 assert (P9:(2000<=Z.of_nat P)%Z) by (pose proof (Z.pow_le_mono_r 4 6 (Z.of_nat k) ltac:(lia) ltac:(lia)) as W6;change (4^6)%Z with 4096%Z in W6;rewrite size_eq;pose proof (lin3xy4_adic.size_at k (S (S j)) ltac:(lia)) as E9;assert (F9:(16<=4^Z.of_nat (S (S j)))%Z) by (change 16%Z with (4^2)%Z;apply Z.pow_le_mono_r;lia);assert (M9:(16*(46*4^Z.of_nat k-8)<=4^Z.of_nat (S (S j))*(46*4^Z.of_nat k-8))%Z) by (apply Z.mul_le_mono_nonneg_r;lia);lia).
 split;[lia|]. split;[unfold fr;lia|]. split;[apply Nat.div_le_lower_bound;unfold fr;lia|].
 rewrite lin3e93_sweep.p4_eq,lin3xx0_root.pow4_two by lia. unfold lin3xw8b_num.thinF.
 set (p:=Z.of_nat P) in *. assert (Lm:Z.of_nat (lin3e714_train.limit P)=((4*p+16)^2)%Z) by (unfold lin3e714_train.limit,p;rewrite Nat2Z.inj_pow;lia). rewrite Lm.
 assert (Pp:(1000*p<=p*p)%Z) by (apply Z.mul_le_mono_nonneg_r;lia). assert (S1:((4*p+16)^2+2<=17*p^2)%Z) by lia.
 assert (S2:(((4*p+16)^2+2)^4<=(17*p^2)^4)%Z) by (apply Z.pow_le_mono_l;split;[pose proof (Z.pow_nonneg (4*p+16) 2 ltac:(clear - P0 p;lia));(clear - H p;lia)|exact S1]).
 assert (E8:((17*p^2)^4=83521*p^8)%Z) by ring.
 set (e:=(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)%Z) in *. assert (E0:(0<=e)%Z) by (clear;unfold e;lia).
 assert (P8:(p^8<=2^(8*e))%Z) by (rewrite (Z.mul_comm 8),(Z.pow_mul_r 2 e 8 E0 ltac:(discriminate));apply Z.pow_le_mono_l;split;[lia|exact Tp]).
 assert (Tw:(2^(2*Z.of_nat (fr k j))=2^96*2^(8*e))%Z) by (clear -E0;rewrite <-Z.pow_add_r by lia;f_equal;unfold e,fr;lia).
 rewrite Tw. rewrite E8 in S2. revert S2 P8. clear. change (2^96)%Z with 79228162514264337593543950336%Z. pose proof (Z.pow_nonneg 2 (8*e) ltac:(lia)) as N. revert N.
 generalize (((4*p+16)^2+2)^4)%Z (p^8)%Z (2^(8*e))%Z. intros. lia.
Qed.
(* The distance to the toll *)
Theorem row_far : (8*Z.of_N (LpN (fr k j))<Z.abs (tollL P-y))%Z.
Proof.
 pose proof cone as ((w & W0 & Ew) & W1 & W2 & P0). pose proof price_adic as Dy. pose proof room_pk as R. pose proof row_big as RB.
 pose proof (lin3xy4_adic.wd_fix k (16*a0) K ltac:(lia)) as Fx0.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 specialize (Fx0 ltac:(lia) (S j)).
 pose proof (lin3h78_wide.toll_form P (proj1 (lin3xu0_row.row_reg k j K J))) as T.
 assert (Vx:(2^(16*a0) | 4^Z.of_nat P)%Z) by (rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
 set (z:=(3*(tollL P-y)-(Ww-9*Z.of_nat P-20))%Z).
 assert (Dz:(2^(16*a0) | z)%Z).
 { replace z with (32*4^Z.of_nat P-3*(y-lin3e39_inst.cT k (S j))-(3*lin3e39_inst.cT k (S j)+Ww))%Z by (unfold z;lia).
   apply Z.divide_sub_r;[apply Z.divide_sub_r;[apply Z.divide_mul_r,Vx|apply Z.divide_mul_r,Dy]|exact Fx0]. }
 assert (Nz:z<>0%Z) by (unfold z;lia).
 pose proof (div_gap (2^(16*a0)) z ltac:(apply Z.pow_pos_nonneg;lia) Dz Nz) as G.
 pose proof (lin3e17_law.LpN_Z (fr k j)) as Lh. rewrite lin3xx0_root.pow4_two in Lh by lia.
 pose proof (lin3xy4_adic.size_top k (S (S j)) ltac:(lia)) as Tp. rewrite <-size_eq in Tp. set (p:=Z.of_nat P) in *.
 set (e:=(Z.of_nat k+Z.of_nat j)%Z) in *.
 assert (E1:(2^(16*(e+11))=2^14*2^(16*e+162))%Z) by (rewrite <-Z.pow_add_r by (clear - Dy Dz Fx0 K Nz P0 Vx e p z;lia);f_equal;unfold e;(clear - Dy Dz Fx0 Vx e p z;lia)).
 assert (E2:(2^(2*Z.of_nat (S (fr k j)))=2^(16*e+162))%Z) by (f_equal;unfold e,fr;lia).
 assert (P2:(p*p<=2^(16*e+162))%Z).
 { transitivity (2^(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)*2^(2*(Z.of_nat k+Z.of_nat (S (S j)))+4))%Z;[apply Z.mul_le_mono_nonneg;(clear - Dy Dz Fx0 P0 Tp Vx e p z;lia)|].
   rewrite <-Z.pow_add_r by (clear - Dy Dz Fx0 K Nz P0 Vx e p z;lia). apply Z.pow_le_mono_r;unfold e;(clear - Dy Dz Fx0 K Nz P0 Vx e p z;lia). }
 rewrite E1 in G. rewrite E2 in Lh. change (2^14)%Z with 16384%Z in G. unfold z in G. revert G Lh P2 W1 W2 P0. generalize (2^(16*e+162))%Z (p*p)%Z. clear. intros. lia.
Qed.
Corollary row_under : (y<tollL P)%Z -> (y+8*Z.of_N (LpN (fr k j))<=tollL P)%Z.
Proof. intro L. pose proof row_far. lia. Qed.
End Row.
End lin3xz4_num.
