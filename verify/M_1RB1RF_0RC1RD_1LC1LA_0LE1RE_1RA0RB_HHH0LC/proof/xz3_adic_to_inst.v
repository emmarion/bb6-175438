(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e259_to_i38_budget e267_to_e581_range e305_to_e311_small
 e30_to_e40_chk e343_to_e695_law e39_to_w08_pow e445_to_i49_final e714_to_x04_gap e736_to_x05_slot e774_to_xf2_cut e83_to_e89_tokj exd_to_xx0_root
 exv_to_exv_rows exv_to_yb1_paid exw_to_xz3_num i03_to_zf0_contact x11_to_xx1_num xs7_to_xw4_visit xv4_to_ya4_high0 xv7_to_ya4_miss1 xy4_adic_to_rest
 xy4_to_xz4_num xz0_to_ze2_plain xz1_to_xz1_band.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xz3_adic.
(* Every row that is far enough from its start has a price in lin3xz3_num.adicAt. The row is an argument: a deck d with the size, factor and shift of row
   j of level k, any start r, any date u.
   floorR k j = 8 (k + j) + 80; row_adicAt2 : k + j + 11 <= 2^(j+1) (u - u/2) is enough; it is lin3xz0_cell.row_adic with the floor and the size facts. *)
Import Znumtheory lin3e41_tow.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Definition floorR (k j:nat) : nat := (8*(k+j)+80)%nat.
Lemma grow46 q : 50*(Z.of_nat q+6)<=4^(Z.of_nat q+6).
Proof. induction q as [|q IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat q)+6) with (Z.succ (Z.of_nat q+6)) by lia. rewrite Z.pow_succ_r by lia. lia. Qed.
Lemma div_join D y c W w : (D | y-c) -> (D | 3*c+W) -> W=3*w -> (D | 3*y+3*w).
Proof. intros A B E. replace (3*y+3*w) with (3*(y-c)+(3*c+W)) by (rewrite E;ring). apply Z.divide_add_r;[apply Z.divide_mul_r;exact A|exact B]. Qed.
Section Row.
Variables (k j:nat).
Hypothesis K : (6<=k)%nat.
Hypothesis J : (j+4<=k)%nat.
Local Notation P := (lin3e38_lvl.PL k (S (S j))).
Local Notation s := (Z.of_nat k+Z.of_nat j).
Lemma four_k : 50*Z.of_nat k<=4^Z.of_nat k.
Proof. pose proof (grow46 (k-6)) as G. replace (Z.of_nat (k-6)+6) with (Z.of_nat k) in G by lia. exact G. Qed.
Lemma size_low : 1000*Z.of_nat k<=Z.of_nat P.
Proof.
 pose proof (lin3xy4_adic.size_at k (S (S j)) ltac:(lia)) as E. pose proof four_k as G. replace (Z.of_nat (S (S j))) with (2+Z.of_nat j) in E by lia. rewrite Z.pow_add_r in E by lia. change (4^2) with 16 in E.
 assert (T:1<=4^Z.of_nat j) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat j) ltac:(lia) ltac:(lia));lia).
 assert (1*(46*4^Z.of_nat k-8)<=4^Z.of_nat j*(46*4^Z.of_nat k-8)) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma floor_pow : scale (floorR k j)=2^96*2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)).
Proof.
 clear. unfold lin3e774_residue.scale,floorR. rewrite lin3xx0_root.pow4_two by lia. symmetry. etransitivity;[symmetry;apply Z.pow_add_r;lia|]. apply (f_equal (Z.pow 2)). lia.
Qed.
Lemma pow_floor : 1000*scale (floorR k j)<=2^(16*(s+11)).
Proof.
 clear. unfold lin3e774_residue.scale,floorR. rewrite lin3xx0_root.pow4_two by lia. set (e:=2*Z.of_nat (8*(k+j)+80)). assert (E:16*(s+11)=16+e) by (unfold e;lia). assert (E0:0<=e) by (unfold e;lia). rewrite E. clearbody e. clear E.
 rewrite Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 2 e ltac:(lia) E0) as Q. change (2^16) with 65536. generalize dependent (2^e). intros q Q. lia.
Qed.
Lemma floors : lin3xx3_fit.floorOK P (floorR k j) /\ Z.of_nat P*Z.of_nat P<=scale (floorR k j).
Proof.
 pose proof size_low as Lo. pose proof (lin3xy4_adic.size_top k (S (S j)) ltac:(lia)) as Tp. 
 assert (P9:2000<=Z.of_nat P) by (pose proof (Z.pow_le_mono_r 4 6 (Z.of_nat k) ltac:(lia) ltac:(lia)) as W6;change (4^6)%Z with 4096%Z in W6;pose proof (lin3xy4_adic.size_at k (S (S j)) ltac:(lia)) as E9;assert (F9:(16<=4^Z.of_nat (S (S j)))%Z) by (change 16%Z with (4^2)%Z;apply Z.pow_le_mono_r;lia);assert (M9:(16*(46*4^Z.of_nat k-8)<=4^Z.of_nat (S (S j))*(46*4^Z.of_nat k-8))%Z) by (apply Z.mul_le_mono_nonneg_r;lia);lia).
 set (p:=Z.of_nat P) in *.
 assert (P0:1000<=p) by lia.
 assert (Lm:Z.of_nat (lin3e714_train.limit P)=(4*p+16)^2) by (unfold lin3e714_train.limit,p;rewrite Nat2Z.inj_pow;lia).
 assert (Pp:1000*p<=p*p) by (apply Z.mul_le_mono_nonneg_r;lia). assert (S1:(4*p+16)^2+2<=17*p^2) by lia.
 assert (S2:((4*p+16)^2+2)^4<=(17*p^2)^4) by (apply Z.pow_le_mono_l;split;[pose proof (Z.pow_nonneg (4*p+16) 2 ltac:(lia));lia|exact S1]).
 assert (E8:(17*p^2)^4=83521*p^8) by ring.
 assert (U8:p*p<=p^8) by (replace (p^8) with (p*p*p^6) by ring;assert (1<=p^6) by (change 1 with (1^6);apply Z.pow_le_mono_l;lia);rewrite <-(Z.mul_1_r (p*p)) at 1;apply Z.mul_le_mono_nonneg_l;lia).
 assert (P8:p^8<=2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4))).
 { clear - Tp P0. set (e:=2*(Z.of_nat k+Z.of_nat (S (S j)))+4) in *. assert (E0:0<=e) by (unfold e;lia). clearbody e. rewrite (Z.mul_comm 8),(Z.pow_mul_r 2 e 8 E0 ltac:(discriminate)). apply Z.pow_le_mono_l. split;[clear - P0;lia|exact Tp]. }
 pose proof floor_pow as Tw.
 set (e3:=2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4))) in *. rewrite E8 in S2. set (e2:=p^8) in *. set (e1:=((4*p+16)^2+2)^4) in *. change (2^96) with 79228162514264337593543950336 in Tw.
 assert (T1:lin3xw8b_num.thinF P<=scale (floorR k j)).
 { unfold lin3xw8b_num.thinF. rewrite Lm,Tw. fold e1. clearbody e1 e2 e3 p. clear - S2 P8 U8 P0 Pp. lia. }
 assert (T2:p*p<=scale (floorR k j)).
 { rewrite Tw. clearbody e1 e2 e3. clear - U8 P8 P0 Pp. lia. }
 split;[|exact T2]. clear - Lo T1 K J P9. unfold p in Lo,P9. unfold lin3xx3_fit.floorOK. rewrite lin3e93_sweep.p4_eq.
 split;[clear T1;lia|]. split;[clear -K;unfold floorR;lia|]. split;[clear T1;apply Nat.div_le_lower_bound;unfold floorR;lia|exact T1].
Qed.
Variables (d:ldat) (r:Z) (u:nat).
Hypothesis Ld : LvD d.
Hypothesis El : dlam d=lin3e39_inst.lamT (S j).
Hypothesis Ek : dkap d=lin3e39_inst.kapT k (S j).
Hypothesis Ep : dP d=P.
Theorem row_adicAt2 : (Z.of_nat (k+j+11)<=2^Z.of_nat (S j)*Z.of_nat (u-u/2)) -> lin3xz3_num.adicAt (dP d) (floorR k j) (lin3e570_row.rowPrice d r u).
Proof.
 intro Far. destruct floors as (Fo & Sq). rewrite Ep. split;[exact Fo|]. pose proof (lin3xy4_adic.wd_cone k K (S j)) as Co. cbv zeta in Co. destruct Co as ((w & W0 & Ew) & W1 & W2 & P0).
 pose proof four_k as G4. pose proof size_low as Lo.
 pose proof (lin3xy4_adic.size_at k 0 ltac:(lia)) as Pu. change (4^Z.of_nat 0) with 1 in Pu. change (lin3e38_lvl.PL k 0) with (lin3e35_kap.PK k) in Pu.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=2*lin3e83_law.pK k+2) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 set (a:=s+11). assert (R:16*a<=lin3e83_law.pK k) by (unfold a;lia).
 pose proof (lin3xy4_adic.wd_fix k (16*a) K ltac:(unfold a;lia) ltac:(lia) (S j)) as Fx.
 assert (Hu:(u/2<=u)%nat) by (apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (lin3xz0_cell.row_adic k j d r u (u/2) a (16*a) K Ld El Ek Hu ltac:(unfold a;lia) R ltac:(rewrite <-Z.mul_assoc;unfold a;lia)) as Av.
 change (lin3e573_order.valueAt d r u (u/2)) with (lin3e570_row.rowPrice d r u) in Av.
 exists (16*a),w. split;[unfold a;lia|]. split.
 { apply (div_join _ _ _ _ _ Av Fx Ew). }
 split;[rewrite <-Ew;split;[exact W1|exact W2]|]. split;[|exact Sq]. unfold a. exact pow_floor.
Qed.
End Row.
End lin3xz3_adic.

Module lin3xz3_inst.
(* The even band AP .. 8.67 X on the rows of pinch, fold and child (decks lin3xu0_row.rD k j, j + 5 <= k): the instance of lin3xz3_band, once.
   band_row : such a row at an even date, date + 1 < deadline, is lin3xz3_band.bandRow with the floor lin3xz3_adic.floorR k j = 8 (k + j) + 80.
   band_law : and it is a lin3xx7_law.LawF with the named slot lin3xz3_band.bandSlot and front bandFront.   band_marks : its layers up to any last date with a marker. *)
Import lin3e41_tow lin3e20_zone lin3xu0_state lin3xv6_kind.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation floorR := lin3xz3_adic.floorR.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate
 lin3e729_caller.returnFields.
Section Row.
Variables k j : nat.
Hypothesis K : 6<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Hypothesis Jm : S u<m.
Hypothesis Ev : u mod 2=0.
Hypothesis Lo : (AP P<y)%Z.
Hypothesis Hi : (100*y<867*X)%Z.
Lemma dh_floor : dh d<floorR k j.
Proof.
 unfold lin3xz3_adic.floorR. clear. destruct j as [|[|z]];[change (k+7<8*(k+0)+80)|change (k+9<8*(k+1)+80)|change (lin3e270_range.span k (lin3e584_row.rowIndex z)<8*(k+S (S z))+80);unfold lin3e270_range.span,lin3e584_row.rowIndex];lia.
Qed.
Lemma far_date : (Z.of_nat (k+j+11)<=2^Z.of_nat (S j)*Z.of_nat (u-u/2))%Z.
Proof. replace (Z.of_nat (k+j+11)) with (Z.of_nat k+Z.of_nat j+11)%Z by (clear;lia). exact (lin3xz4_num.date_far k j K J5). Qed.
Theorem band_row : lin3xz3_band.bandRow d r u (S j) (floorR k j).
Proof.
 pose proof (lin3xy4_law.floor_of k j K J5) as U12. pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ Big) as Sp. destruct (lin3xw4_row.row_scale k j K J) as (H2 & _).
 pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as Rd.
 unfold lin3xz3_band.bandRow. cbv zeta. change (lin3e570_row.rowPrice d r u) with y.
 split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact Rd|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[exact Lo|]. split;[exact Hi|]. split.
 - split;[exact Ev|]. split;[exact H2|]. split;[exact dh_floor|]. split.
   + apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
   + exact (lin3xz3_adic.row_adicAt2 k j K J d r u (proj1 (lin3xu0_row.row_is k j K J)) (lin3xu0_row.row_lam k j K J) (lin3xu0_row.row_kap k j K J) (lin3xu0_row.row_size k j K J) far_date).
 - intros a A. exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A).
Qed.
Theorem band_marks h : S u<h -> 0<wideMarker d r (h-1) -> lin3v13_scan.guardsV d r (S u) (u/2) (h-S u).
Proof. exact (lin3xz3_band.band_layers d r u (S j) (floorR k j) band_row h). Qed.
Hypothesis Last : 0<wideMarker d r (m-1).
Theorem band_law : lin3xx7_law.LawF k j (lin3xz3_band.bandSlot (floorR k j) d r u) (lin3xz3_band.bandFront P y u).
Proof.
 assert (Rw:lin3xy4_law.rowDate k j m) by exact (conj Jm (conj (le_n _) Last)). pose proof band_row as H. destruct (lin3xv6_link.rok j) as (R0 & R1).
 pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3h78_wide.toll_form _ Rs0) as Ft. pose proof (lin3w11_rows.size_pow _ (proj1 Rs0)) as Sp.
 pose proof (lin3xy4_law.floor_of k j K J5) as U12.
 apply (lin3xy4_law.law_from k j K J5 Rw Ev).
 - change (lin3e570_row.rowPrice d r u) with y. lia.
 - intros A R z c Fl Wk St Rt. exact (lin3xz3_band.band_visit d r u (S j) (floorR k j) H A m R z c Fl Wk ltac:(lia) St Rt).
 - intros m' (_ & Lm & L1) mg fr lo hi Q0 Q1 Q2 Q3.
   exact (lin3xz3_band.band_walk d r u (S j) (floorR k j) H m' ltac:(lia) L1 mg fr lo hi (lin3xy4_law.clear_of k j K J5 (S u) ltac:(lia)) Q0 Q1 Q2 Q3).
 - exact (band_marks m Jm Last).
 - exact (lin3xz3_band.band_slot d r u (S j) (floorR k j) H _ R0 R1).
Qed.
End Row.
End lin3xz3_inst.
