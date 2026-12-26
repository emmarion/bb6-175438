(* lin3yb7_w_xz6_cell (stage lin3xz6; from lin3xy4_cell and lin3yb7_w_xz0_cell by work/lin3xz6/gen4.py): THE COLLISION CELL ONE BEFORE ITS LAST DATE.  Any row (d,r), date x = 0 mod 4, last date S x, 399.9 X < 15 A <= 472 X.
     edgeCell d r x i : the premises: sizes, readyRow d r i x (S x), the price band, windowed, the missed dates, clearOK.  No date bound but 12 <= x.
     apart d r x      : the one number premise: the rest of the fee is in neither thin set (KE side lin3xw8b_num.thin7, K1 side lin3xz6_num.thinG);
     cell_apart       : apart from the ladder's sizes dlam = lamT (S j), dkap = kapT k (S j), dP = PL k (S (S j)) and k + j + 6 <= 2^(j+1) (S t - S t / 2), t the date of the fee (lin3yb7_w_xz0_cell.row_adic);
     cell_visit1      : the visit;   cell_walk1 : no layer, exit FV from every front;   cell_raised1 : last date S (S x), marker 0 gone, exit FV.
   No route, no ledger, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xz6_num lin3xz6_read lin3yb7_w_xz0_cell lin3xz1_walk lin3xz1_plain lin3xy4_adic lin3xy4_rest lin3xy4_adic lin3xy4_rest lin3xy4_law lin3xy4_walk lin3xx7_law lin3xw8b_num lin3xw8b_read lin3xw8_pick lin3xw4_row lin3xu0_row lin3xu0_state lin3xy0_row lin3xw7_ready lin3xv6_link lin3xv6_kind lin3xw8_fold lin3xw2_fold lin3xv7_num lin3xv7_read lin3f23_bottom lin3ya8_z_xu3_core lin3xu3_core lin3b1_jump lin3e105_skel lin3e35_hcr lin3e42_fast lin3e722_place lin3e271_full lin3e772_index lin3e775_seed lin3e775_walk lin3e666_tail lin3e674_clock lin3e305_room lin3i12_fee lin3e83_law lin3e35_kap lin3e39_inst lin3e38_lvl lin3ex5_tie lin3xx0_root lin3e775_law lin3xx7_strip lin3xu0_walk lin3ya8_z_xu0_walk lin3xd7_spent lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require lin3e20_zone lin3e573_order lin3e716_iter lin3e725_tag lin3e766_roll lin3f27_link lin3h97_row lin3i42_link.
From L3 Require lin3xy4_cell lin3xy4_adic lin3xy4_rest lin3xy4_law lin3xy4_walk lin3xx7_law lin3xw8b_num lin3xw8b_read lin3xw8_pick lin3xw4_row lin3xu0_row lin3xu0_state lin3xy0_row lin3xw7_ready lin3xv6_link lin3xv6_kind lin3xw8_fold lin3xw2_fold lin3xv7_num lin3xv7_read lin3f23_bottom lin3ya8_z_xu3_core lin3xu3_core lin3b1_jump lin3e105_skel lin3e35_hcr lin3e42_fast lin3e722_place lin3e271_full lin3e772_index lin3e775_seed lin3e775_walk lin3e666_tail lin3e674_clock lin3e305_room lin3i12_fee lin3e83_law lin3e35_kap lin3e39_inst lin3e38_lvl lin3ex5_tie lin3xx0_root lin3e775_law lin3xx7_strip lin3xu0_walk lin3ya8_z_xu0_walk lin3xd7_spent lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require lin3e20_zone lin3e573_order lin3e716_iter lin3e725_tag lin3e766_roll lin3f27_link lin3h97_row lin3i42_link.
From L3 Require lin3e331_unit.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3e38_sz lin3e9_unit lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3xt2_even lin3e695_drop lin3e570_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e664_head lin3e675_zero lin3e716_rear lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3i49_form lin3i41_prices lin3e735_fee lin3f27_link.
From L3 Require lin3xx7_strip lin3xx7_read lin3xd0_row lin3xt9_core lin3e664_solid lin3e544_head lin3e530_ledger lin3e566_stream lin3xw4_link lin3xw4_visit lin3xw4_num lin3xw4_read lin3xw4_res lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya8_z_xu3_core lin3xu3_back lin3e288_reserve lin3exk_root lin3xu3_num lin3e776_enough lin3e42_fast lin3e39_sz lin3h101_row lin3e724_tok lin3e722_gap lin3e768_prior lin3e767_fund lin3e570_slots lin3e566_core lin3e669_align lin3e525_tick lin3e594_prefix lin3e774_residue lin3e772_index lin3e271_full lin3e9_unit lin3e39_inst.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_scan lin3xs6_z_x92_scan.
From L3 Require lin3e331_unit.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3e38_sz lin3e9_unit lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3xt2_even lin3e695_drop lin3e570_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e664_head lin3e675_zero lin3e716_rear lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3i49_form lin3i41_prices lin3e735_fee lin3f27_link.
From L3 Require lin3xx7_strip lin3xx7_read lin3xd0_row lin3xt9_core lin3e664_solid lin3e544_head lin3e530_ledger lin3e566_stream lin3xw4_link lin3xw4_visit lin3xw4_num lin3xw4_read lin3xw4_res lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya8_z_xu3_core lin3xu3_back lin3e288_reserve lin3exk_root lin3xu3_num lin3e776_enough lin3e42_fast lin3e39_sz lin3h101_row lin3e724_tok lin3e722_gap lin3e768_prior lin3e767_fund lin3e570_slots lin3e566_core lin3e669_align lin3e525_tick lin3e594_prefix lin3e774_residue lin3e772_index lin3e271_full lin3e9_unit lin3e39_inst.
From L3 Require Import lin3ya8_z_xv4_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Definition cell1 d r (x i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ x mod 4=0 /\ 12<=x /\
 (dM d<y)%Z /\ (0<y)%Z /\ (100*y<=1066*X)%Z /\
 (x mod 2=0 /\ (y<=AP P)%Z /\ (lin3xu2_core.onStrip P 0 y /\ x mod 4=0) /\ 2<=dh d /\ dh d+0<P /\ 0<=P/2 /\ lin3xu2_seed.windowed P (dh d) y) /\
 (y<tollL P)%Z /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition edgeCell d r (x i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\ x mod 4=0 /\ (dM d<y)%Z /\
 (3999*X<150*(12*Z.of_nat P+16+4*y))%Z /\ (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z /\ 2<=dh d /\ dh d<P /\ lin3xu2_seed.windowed P (dh d) y /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Lemma cell_one d r x i : edgeCell d r x i -> cell1 d r x i.
Proof.
 intros (RA & Pl & Kp & Rd & X12 & M4 & Q & Lo & Hi & H2 & H3 & W & Ea & Cl). pose proof (proj1 RA) as Rg. pose proof (proj1 Rg) as Big. pose proof (lin3w11_rows.size_pow _ Big) as Sp.
 pose proof (lin3h78_wide.ap_form _ Rg) as Ap. pose proof (lin3h78_wide.toll_form _ Rg) as Tl. unfold cell1. cbv zeta.
 split;[exact RA|]. split;[exact Pl|]. split;[exact Kp|]. split;[exact Rd|]. split;[exact M4|]. split;[exact X12|]. split;[exact Q|]. split;[lia|]. split;[lia|]. split.
 - split;[pose proof (Nat.div_mod_eq x 4);replace x with (2*(x/4)*2) by lia;apply Nat.Div0.mod_mul|]. split;[lia|]. split;[split;[|exact M4]|].
   + assert (E1:(lin3e774_residue.scale (dP d)=4*lin3e774_residue.scale (dP d-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
     unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart,lin3e772_index.chargeAt in *. cbn [lin3xu2_seed.raise]. rewrite !lin3e774_residue.scaleS. replace (S (dP d-1)) with (dP d) by lia.
     change (4^Z.of_nat (dP d))%Z with (lin3e774_residue.scale (dP d)) in *. lia.
   + split;[exact H2|]. split;[lia|]. split;[lia|exact W].
 - split;[lia|]. split;[exact Ea|exact Cl].
Qed.
Section Cell.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : cell1 d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma half_le : x/2<=x. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma forms : (AP P=8*4^Z.of_nat P-3*Z.of_nat P-12 /\ 3*tollL P=32*4^Z.of_nat P-9*Z.of_nat P-20 /\ 65536*(Z.of_nat P+2)<4^Z.of_nat P)%Z.
Proof.
 pose proof (proj1 (proj1 H)) as R.
 split;[exact (lin3h78_wide.ap_form _ R)|]. split;[exact (lin3h78_wide.toll_form _ R)|exact (lin3w11_rows.size_pow _ (proj1 R))].
Qed.
Lemma pos_price : (0<=y)%Z.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & A & _). lia. Qed.
Lemma marks j : j<x/2 -> (valueAt d r x j<=AP P)%Z.
Proof.
 intro Hj. destruct H as (_ & Pl & Kp & Rd & Jm & X12 & _ & A & B & _). destruct (Rd ltac:(lia)) as (V & L & _). destruct V as (D & _ & Cap & _). destruct forms as (Fa & _ & S0).
 assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia). pose proof half_le as Hx.
 assert (X0:(0<4^Z.of_nat P)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (T:(3*valueAt d r x (x/2-1)<=valueAt d r x (S (x/2-1)))%Z).
 { apply lin3x11_guard.third_marker;[exact D|exact Kp|rewrite L;pose proof (lin3e766_growth.fifty i) as F;lia|lia|].
   replace (S (x/2-1)) with (x/2) by lia. change (0<=y)%Z. lia. }
 replace (S (x/2-1)) with (x/2) in T by lia. change (valueAt d r x (x/2)) with y in T.
 pose proof (lin3e573_order.mark_order d r x j x (x/2-1) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. lia.
Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2).
Proof.
 pose proof H as (RA & Pl & _ & Rd & Jm & X12 & _). destruct (Rd ltac:(lia)) as (V & L & _). pose proof V as (D & Rg & Cap & _). pose proof half_le as Hx.
 unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall. intros j I. apply in_seq in I.
 pose proof (marks j ltac:(lia)) as A. pose proof (lin3e573_order.mark_order d r (x-1) j x j D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) as B.
 change (lin3e530_ledger.passAt (dlam d) (dkap d) r (x-1) j) with (valueAt d r (x-1) j).
 pose proof (lin3e38_sz.KR_R P Rg) as K1. pose proof (lin3e38_sz.AP_R P Rg) as A1. pose proof (lin3e38_sz.L_A P Rg) as L1. pose proof (lin3e38_sz.A_big P Rg) as B1. pose proof (lin3e38_sz.n_A P Rg) as N1. lia.
Qed.
Lemma low_slot : exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof.
 pose proof old_intact as Old.
 pose proof H as (RA & Pl & _ & Rd & Jm & X12 & _ & _ & _ & (Ev & Ld & _ & H2 & J & _) & _). destruct (Rd ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 destruct (lin3xx7_strip.row_scan d r x V Rp Du Old ltac:(lia) ltac:(lia) Ld) as (Sc & LP & _).
 pose proof (lin3e669_align.floor_value d r x 0 V ltac:(lia)) as A0. rewrite (lin3xu3_back.value_zero d r x (proj1 V)) in A0. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3xd0_row.cross_short d (lin3e570_row.rowIn d r x) (lin3e594_prefix.saved d r x (x/2)) 0%N 0%N (Z.to_N (lin3e570_row.rowIn d r x+Z.of_N (lin3e9_unit.bOf (S P) 0))) Sc (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & a & b & _ & E0 & CD & _).
 rewrite LP in CD. exists (lin3e15_ucls.ue (dcl d)),a,b. exact (conj E0 CD).
Qed.
Lemma row_mod : (y mod 4=3)%Z.
Proof. destruct H as (_ & Pl & _ & _ & _ & X12 & _). pose proof (Nat.div_lt x 2 ltac:(lia) ltac:(lia)). exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(lia)). Qed.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
Local Notation fee := (lin3e271_full.train_cost P (lin3e570_row.rowPrice d r (S t)) (lin3e570_row.rowPrice d r (S (S t)))).
(* the slot at date t + 3 : the fee, the older word, and that the visit is paid *)
Theorem slot_cell : x=t+3 -> exists j gf,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some fee,Some gf) /\ lin3e776_enough.enoughSlot P fee /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3.
Proof.
 intro E1. pose proof H as (RA & Pl & _ & Rd & Jm & X12 & _ & _ & _ & _ & _ & Early & _). destruct (Rd ltac:(lia)) as (V & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 (proj2 Pl)) as D4. pose proof RA as (Rg & Ch & _).
 destruct (lin3w12_rowg.slot_any d r (lin3e565_tail.thirdLength x) 3 x RA D4 L2 (le_n _) E1 Early) as (Bg & _).
 rewrite (lin3e768_prior.phase_three d r x E1) in Bg|-*. cbn [lin3i42_link.botOKG] in Bg. destruct Bg as (_ & _ & (_ & A5 & A6' & A7)).
 do 2 eexists. split;[reflexivity|]. split;[|exact (conj A5 A7)].
 exact (lin3e776_enough.fee_enough P _ _ Rg (proj1 (Early (S t) ltac:(lia))) (proj1 (Early (S (S t)) ltac:(lia)))).
Qed.
End Cell.
Definition apart d r (x:nat) : Prop := let P:=dP d in let t:=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x) in
 let g1:=lin3xy4_rest.restForm P (lin3e570_row.rowPrice d r x) (lin3e570_row.rowPrice d r (S t)) (lin3e570_row.rowPrice d r (S (S t))) in
 ~lin3xw8b_num.thin7 P (Z.to_N g1) /\ ~lin3xz6_num.thinG P (Z.to_N g1).
Section Row.
Variables (d:ldat) (r:Z) (u i:nat).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Hypothesis H : cell1 d r u i.
Let RA : lin3e42_fast.RegA P := proj1 H.
Let Pl : lin3e725_tag.plainRow d r := proj1 (proj2 H).
Lemma phase_c : u=t+3.
Proof. pose proof H as (_ & _ & _ & _ & M4 & X12 & _). exact (lin3xi2_spent.date40 _ M4 X12). Qed.
Lemma early_at a : 1<=a<u -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a).
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). exact (E a). Qed.
Lemma u_far : 12<=u. Proof. pose proof H as (_ & _ & _ & _ & _ & U & _). exact U. Qed.
Lemma Y0 : (0<=y)%Z. Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & A & _). lia. Qed.
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma rest_at : (exists v,lin3xu2_core.cascade P 0 y=(nil,(P,P,lin3e775_seed.lowStart P y,v))) /\
 g1=(Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))%Z /\ (0<g1)%Z.
Proof.
 pose proof u_far as U. pose proof phase_c as Ph. pose proof (proj1 (proj2 Pl)) as D4.
 assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 exact (lin3xy4_rest.rest_form P y b c RA D4 (proj1 (early_at (S t) ltac:(lia))) (proj1 (early_at (S (S t)) ltac:(lia))) Y0 ltac:(lia) Hi).
Qed.
Lemma need_at : lin3xw8_pick.needR P=(8*Z.of_N (lin3b1_jump.LpN (2*P+2))-6*Z.of_nat P-4)%Z.
Proof.
 pose proof RA as (Rg & Ch & _).
 pose proof (lin3xu3_num.need_form P Rg Ch) as N. pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E.
 replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P))%Z in E by lia. rewrite !Z.pow_add_r in E by lia. change (4^3)%Z with 64%Z in E.
 unfold lin3xw8_pick.needR. unfold lin3e774_residue.scale in N. lia.
Qed.
Hypothesis Apart : apart d r u.
Local Notation fee := (lin3e271_full.train_cost P b c).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)).
Lemma cell_pick : lin3xw8b_num.room7 P (Z.to_N g1) 1 \/ lin3xw8b_num.rung_takes P (Z.to_N g1).
Proof.
 pose proof rest_at as ((v & Ec) & Eg & Pos). pose proof u_far as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof phase_c. pose proof (early_at (S t) ltac:(lia)) as Yb. pose proof (early_at (S (S t)) ltac:(lia)) as Zb.
 pose proof (lin3e724_tok.gold P _ _ RA D4 Yb Zb) as (_ & Fr). pose proof (lin3e722_place.good_fee P _ _ RA D4 Yb Zb) as (Fu & _). change (Z.to_N _) with fee in Fu. change (lin3e271_full.train_cost P _ _) with fee in Fr.
  pose proof (low_slot d r u i H) as Sl. pose proof (row_mod d r u i H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W Y0 Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
 replace (P+(P-P)) with P in Cb,C4 by lia. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. pose proof need_at as Ne.
 assert (Md:exists zz,Z.of_nat P=(4*zz)%Z). { apply Nat.Lcm0.mod_divide in D4. destruct D4 as [zz Ez]. exists (Z.of_nat zz). lia. }
 destruct (lin3xw8b_num.pick7 P (Z.to_N g1) ltac:(lia) Ne) as [T|R].
 - intros _. rewrite Z2N.id by lia. destruct Md as (zz & Md). rewrite Eg. clear - Fr C4 Ne Md. lia.
 - rewrite Z2N.id by lia. lia.
 - exfalso. exact (proj1 Apart T).
 - exact R.
Qed.
Lemma cell_pick1 : lin3xz6_num.roomG P (Z.to_N g1) 1 \/ lin3xz6_num.rungG_takes P (Z.to_N g1).
Proof.
 pose proof rest_at as ((v & Ec) & Eg & Pos). pose proof u_far as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof phase_c. pose proof (early_at (S t) ltac:(lia)) as Yb. pose proof (early_at (S (S t)) ltac:(lia)) as Zb.
 pose proof (lin3e724_tok.gold P _ _ RA D4 Yb Zb) as (_ & Fr). pose proof (lin3e722_place.good_fee P _ _ RA D4 Yb Zb) as (Fu & _). change (Z.to_N _) with fee in Fu. change (lin3e271_full.train_cost P _ _) with fee in Fr.
  pose proof (low_slot d r u i H) as Sl. pose proof (row_mod d r u i H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W Y0 Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
 replace (P+(P-P)) with P in Cb,C4 by lia. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. pose proof need_at as Ne0. pose proof (lin3xz6_num.need_G P ltac:(lia) Ne0) as Ne.
 assert (Md:exists zz,Z.of_nat P=(4*zz)%Z). { apply Nat.Lcm0.mod_divide in D4. destruct D4 as [zz Ez]. exists (Z.of_nat zz). lia. }
 destruct (lin3xz6_num.pickG P (Z.to_N g1) ltac:(lia) Ne) as [T|R].
 - intros _. rewrite Z2N.id by lia. destruct Md as (zz & Md). rewrite Eg. pose proof (lin3s7_blk.LpN_S (2*P+1)) as L4. replace (S (2*P+1)) with (2*P+2) in L4 by lia. clear - Fr C4 Ne Ne0 Md L4. lia.
 - rewrite Z2N.id by lia. lia.
 - exfalso. exact (proj2 Apart T).
 - exact R.
Qed.
Theorem cell_read mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg lin3f27_link.FV slot.
Proof.
 intros R0 R1. exists (4*P+13). split;[lia|]. split;[lia|]. intros q s Q1 Q2 Fr.
  destruct (slot_cell d r u i H phase_c) as (js & gf & F & _ & Pb & Rb). unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 pose proof rest_at as ((v & Ec) & Eg & Pos). pose proof u_far as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (low_slot d r u i H) as Sl. pose proof (row_mod d r u i H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W Y0 Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & All & Tk & T0 & _).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct cell_pick as [Rm|(w & Wh & CB & Eb)].
 - rewrite Gg in Rm.
   destruct (lin3xw8b_read.read_drop7 1 mg P (Z.to_N (v-2)) nil (2*P+2) _ _ 1 q s (le_n _) ltac:(lia) R0 R1 ltac:(constructor;[exact Hm|constructor]) Tk T0 eq_refl ltac:(cbn [length];lia) Rm Q1 Q2 Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
   destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P 0 (q+2*P+6+1) e1 gf ltac:(lia) R ltac:(lia) D4 (proj1 (proj2 RA)) ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
   + replace (q+(4*P+13)) with (q+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (S (2*P+2)) by lia.
     cbn [List.app] in D1. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - rewrite Gg in CB,Eb. rewrite <-(N2Z.inj_mul 6) in Wh.
   destruct (lin3xw8b_read.read_coll7 1 mg P (Z.to_N (v-2)) (Z.to_N (lin3e775_walk.shortToken P P (lin3e775_seed.lowStart P y)-2)) _ gf w q s (le_n _) ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Wh CB Eb Pb Rb Q1 Q2 Fr) as (o & l & e & S1 & Me & D1).
   exists o,l,e. split;[exact S1|]. split.
   + unfold lin3xs6_z_i42_link.stateG. cbn [fst snd lin3f27_link.fK lin3h97_link.sH]. replace (q+(4*P+13)) with (q+4*P+13) by lia. exact Me.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia. exact (D1 T).
Qed.
Theorem cell_F1 mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg lin3f27_link.FV slot.
Proof.
 intros R0 R1 q s Q1 Q2 Fr. unfold lin3xz1_walk.readsTo.
  destruct (slot_cell d r u i H phase_c) as (js & gf & F & _ & Pb & Rb). unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 pose proof rest_at as ((v & Ec) & Eg & Pos). pose proof u_far as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (low_slot d r u i H) as Sl. pose proof (row_mod d r u i H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W Y0 Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & All & Tk & T0 & _).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct cell_pick1 as [Rm|(w & Wh & CB & Eb)].
 - rewrite Gg in Rm.
   destruct (lin3xz6_read.read_dropG mg P (Z.to_N (v-2)) _ _ 1 q s ltac:(lia) R0 R1 Hm Tk T0 Rm Q1 Q2 Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
   destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P 0 (q+2*P+6) e1 gf ltac:(lia) R ltac:(lia) D4 (proj1 (proj2 RA)) ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e,(q+4*P+12). split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split;[|split;[lia|split;[lia|]]].
   + replace (q+4*P+12) with (q+2*P+6+0+(2*P+3)+3) by lia. exact End.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia.
     rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - rewrite Gg in CB,Eb. rewrite <-(N2Z.inj_mul 6) in Wh.
   destruct (lin3xz6_read.read_collG mg P (Z.to_N (v-2)) (Z.to_N (lin3e775_walk.shortToken P P (lin3e775_seed.lowStart P y)-2)) _ gf w q s ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Wh CB Eb Pb Rb Q1 Q2 Fr) as (o & l & e & S1 & Me & D1).
   exists o,l,e,(q+4*P+12). split;[exact S1|]. split;[exact Me|]. split;[lia|]. split;[lia|].
   intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia. exact (D1 T).
Qed.
End Row.
Section Apart.
Variables (k j:nat) (d:ldat) (r:Z) (u i:nat).
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Hypothesis El : dlam d=lin3e39_inst.lamT (S j).
Hypothesis Ek : dkap d=lin3e39_inst.kapT k (S j).
Hypothesis Ep : dP d=lin3e38_lvl.PL k (S (S j)).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Local Notation Cc := (lin3e39_inst.cT k (S j)).
Local Notation Ww := (lin3xy4_adic.Wd k (S j)).
Local Notation Kc := (5*lin3xy4_adic.Wd k (S j)-27*Z.of_nat (dP d)-42)%Z.
Hypothesis H : cell1 d r u i.
Local Notation a0 := (Z.of_nat k+Z.of_nat j+6)%Z.
Hypothesis Far : (a0<=2^Z.of_nat (S j)*Z.of_nat (S t-S t/2))%Z.
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma room_pk : (16*a0<=lin3e83_law.pK k)%Z.
Proof.
 pose proof (lin3xy4_adic.size_at k 0 ltac:(lia)) as Pu. change (4^Z.of_nat 0)%Z with 1%Z in Pu. change (lin3e38_lvl.PL k 0) with (lin3e35_kap.PK k) in Pu.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 assert (G:forall q,(50*(Z.of_nat q+7)<=4^(Z.of_nat q+7))%Z).
 { induction q as [|q IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat q)+7)%Z with (Z.succ (Z.of_nat q+7)) by lia. rewrite Z.pow_succ_r by lia. lia. }
 specialize (G (k-7)). replace (Z.of_nat (k-7)+7)%Z with (Z.of_nat k) in G by lia. lia.
Qed.
Lemma dates_far : (a0<=2^Z.of_nat (S j)*Z.of_nat (S t-S t/2))%Z /\ (a0<=2^Z.of_nat (S j)*Z.of_nat (S (S t)-S (S t)/2))%Z.
Proof.
 split;[exact Far|]. eapply Z.le_trans;[exact Far|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|]. pose proof (Nat.div_mod_eq (S t) 2). pose proof (Nat.div_mod_eq (S (S t)) 2). pose proof (Nat.mod_upper_bound (S t) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (S t)) 2 ltac:(lia)). lia.
Qed.
Lemma price_adic : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z.
Proof.
 pose proof dates_far as (D1 & D2). pose proof room_pk as R. pose proof (proj1 (proj1 (proj1 (proj2 H)))) as Ld. assert (T0:(0<=2^Z.of_nat (S j))%Z) by (apply Z.pow_nonneg;lia).
 split;[refine (lin3yb7_w_xz0_cell.row_adic k j d r (S t) (S t/2) a0 (16*a0) K Ld El Ek _ _ R _)|refine (lin3yb7_w_xz0_cell.row_adic k j d r (S (S t)) (S (S t)/2) a0 (16*a0) K Ld El Ek _ _ R _)];try (apply Nat.Div0.div_le_upper_bound;lia);lia.
Qed.
Lemma cell_cone : (exists w,0<=w /\ Ww=3*w)%Z /\ (19*Z.of_nat P<=Ww)%Z /\ (Ww<=Z.of_nat P*Z.of_nat P)%Z /\ (1000<=Z.of_nat P)%Z.
Proof. rewrite Ep. exact (lin3xy4_adic.wd_cone k K (S j)). Qed.
Lemma thin_size : (12*lin3xw8b_num.thinF P+4*Kc+5000<2^(16*a0))%Z.
Proof.
 pose proof cell_cone as (_ & _ & W2 & P0). pose proof (lin3xy4_adic.size_top k (S (S j)) ltac:(lia)) as Tp. rewrite <-Ep in Tp. set (p:=Z.of_nat P) in *.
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
Theorem rest_thin : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof.
 pose proof (rest_at d r u i H Lo Hi) as (_ & _ & Pos). pose proof cell_cone as ((w & W0 & Ew) & W1 & W2 & P0). pose proof price_adic as (Db & Dc). pose proof room_pk as R.
 assert (Pk:(lin3e35_kap.PK k<=P)%nat) by (rewrite Ep;change (lin3e38_lvl.PL k (S (S j))) with (Pnx (lin3e38_lvl.PL k (S j)));clear;induction j as [|i IH];[cbn;unfold Pnx;lia|change (lin3e38_lvl.PL k (S (S i))) with (Pnx (lin3e38_lvl.PL k (S i)));unfold Pnx in *;lia]).
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 pose proof (lin3xy4_adic.wd_fix k (16*a0) K ltac:(lia) ltac:(lia) (S j)) as Fx.
 assert (Dv:(2^(2*(8*a0)) | 3*g1+Kc)%Z).
 { replace (2*(8*a0))%Z with (16*a0)%Z by ring. unfold lin3xy4_rest.restForm.
   assert (Vx:(2^(16*a0) | X)%Z) by (rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   exact (lin3xy4_cell.rest_div _ _ _ _ _ _ _ _ Vx Db Dc Fx). }
 refine (lin3xy4_rest.thin7_none P Kc (8*a0) g1 ltac:(lia) _ ltac:(lia) ltac:(lia) Dv Pos (need_at d r u i H) _).
 - exists (5*w-15*Z.of_nat P-21)%Z. lia.
 - replace (2*(8*a0))%Z with (16*a0)%Z by ring. exact thin_size.
Qed.
Theorem rest_thinG : ~lin3xz6_num.thinG P (Z.to_N g1).
Proof.
 pose proof (rest_at d r u i H Lo Hi) as (_ & _ & Pos). pose proof cell_cone as ((w & W0 & Ew) & W1 & W2 & P0). pose proof price_adic as (Db & Dc). pose proof room_pk as R.
 assert (Pk:(lin3e35_kap.PK k<=P)%nat) by (rewrite Ep;change (lin3e38_lvl.PL k (S (S j))) with (Pnx (lin3e38_lvl.PL k (S j)));clear;induction j as [|i IH];[cbn;unfold Pnx;lia|change (lin3e38_lvl.PL k (S (S i))) with (Pnx (lin3e38_lvl.PL k (S i)));unfold Pnx in *;lia]).
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 pose proof (lin3xy4_adic.wd_fix k (16*a0) K ltac:(lia) ltac:(lia) (S j)) as Fx.
 assert (Dv:(2^(2*(8*a0)) | 3*g1+Kc)%Z).
 { replace (2*(8*a0))%Z with (16*a0)%Z by ring. unfold lin3xy4_rest.restForm.
   assert (Vx:(2^(16*a0) | X)%Z) by (rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   exact (lin3xy4_cell.rest_div _ _ _ _ _ _ _ _ Vx Db Dc Fx). }
 refine (lin3xz6_num.thinG_none P Kc (8*a0) g1 ltac:(lia) _ ltac:(lia) ltac:(lia) Dv Pos (lin3xz6_num.need_G P ltac:(lia) (need_at d r u i H)) _).
 - exists (5*w-15*Z.of_nat P-21)%Z. lia.
 - replace (2*(8*a0))%Z with (16*a0)%Z by ring. exact thin_size.
Qed.
Theorem cell_apart : apart d r u.
Proof. exact (conj rest_thin rest_thinG). Qed.
End Apart.
Section Law.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis E : edgeCell d r x i.
Hypothesis Apart : apart d r x.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r x)).
Lemma plain_cell : lin3xz1_plain.plainDate d r x i.
Proof.
 pose proof (cell_one d r x i E) as (RA & Pl & _ & Rd & _ & X12 & _ & _ & _ & (_ & Cap & _) & Tl & Ea & Cl). unfold lin3xz1_plain.plainDate. cbv zeta.
 exact (conj RA (conj Pl (conj Rd (conj X12 (conj Cap (conj Tl (conj Ea Cl))))))).
Qed.
Lemma band : (3999*4^Z.of_nat P<150*(12*Z.of_nat P+16+4*y))%Z /\ (15*(12*Z.of_nat P+16+4*y)<=472*4^Z.of_nat P)%Z.
Proof. destruct E as (_ & _ & _ & _ & _ & _ & _ & Lo & Hi & _). exact (conj Lo Hi). Qed.
Theorem cell_visit1 A R z c0 : lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c0 -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c0 -[lin3r_rules.tm]->* dst /\ A (lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (slot R)) (S x) [] dst.
Proof.
 intros Fl Wk St Rt. pose proof (cell_one d r x i E) as H. pose proof (old_intact d r x i H) as Old. destruct (slot_cell d r x i H (phase_c d r x i H)) as (js & gf & F & Fee & _).
 pose proof H as (_ & Pl & _ & Rdy & _ & X12 & Q & _ & _ & (Ev & Cap & (On & _) & H2 & N1 & _ & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 apply (lin3xx7_strip.deep_visit (fun P0=>lin3xu2_row.cascadeBack P0 0) A d r i x (S x) R z c0 Fl Wk ltac:(lia) Rdy Q ltac:(lia) Cap Ev ltac:(lia));[|rewrite F;exact Fee|exact St|exact Rt].
 exact (lin3xx7_strip.low_walk d r x V Rp Du Old ltac:(lia) ltac:(lia) Cap H2 0 N1 W On).
Qed.
Lemma cell_slot mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg lin3f27_link.FV slot.
Proof. intros R0 R1. exact (cell_read d r x i (cell_one d r x i E) (proj1 band) (proj2 band) Apart mg R0 R1). Qed.
Lemma cell_E mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotE P mg lin3f27_link.FV slot.
Proof. intros R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (cell_slot mg R0 R1)). Qed.
Lemma cell_front1 mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg lin3f27_link.FV slot.
Proof. intros R0 R1. exact (cell_F1 d r x i (cell_one d r x i E) (proj1 band) (proj2 band) Apart mg R0 R1). Qed.
Theorem cell_walk1 mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r x (S x)+4<=limit P ->
 lin3ya8_z_xv4_link.walkB mg P (fr,3) (lin3f27_link.FV,3) lo hi (lin3f27_link.rowGrow d r x (S x)) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (slot T)).
Proof.
 intros R0 R1 Lo Hi. pose proof (lin3xz1_plain.edge_walk d r x i plain_cell _ _ _ cell_E cell_front1 mg fr lo hi R0 R1 Lo Hi) as G. destruct fr;exact G.
Qed.
Theorem cell_raised1 mg fr lo hi : lin3exv_edge.spentMark d r (S x) -> lin3e716_turn.digitOK d r (S x) -> fr<>lin3f27_link.FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r x (S (S x))+4<=limit P ->
 lin3ya8_z_xv4_link.walkB mg P (fr,3) (lin3f27_link.FV,3) lo hi (lin3f27_link.rowGrow d r x (S (S x))) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S (S x)) (slot T)).
Proof. exact (lin3xz1_plain.edge_raised d r x i plain_cell _ _ cell_E mg fr lo hi). Qed.
End Law.
