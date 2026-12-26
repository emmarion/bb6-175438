(* lin3xz3_inst, by hand (stage lin3xz3): THE EVEN BAND AP .. 8.67 X ON THE ROWS OF PINCH, FOLD AND CHILD (decks lin3xu0_row.rD k j, j + 5 <= k): the instance of lin3xz3_band, once.
   band_row : such a row at an even date, date + 1 < deadline, is lin3xz3_band.bandRow with the floor lin3xz3_adic.floorR k j = 8 (k + j) + 72.
   band_law : and it is a lin3xx7_law.LawF with the named slot lin3xz3_band.bandSlot and front bandFront.   band_marks : its layers up to any last date with a marker.
   No level cap, no width, no test. *)
From L3 Require lin3xv6_link lin3xz3_band lin3xz3_adic lin3xz4_num lin3xy4_law lin3xw4_row lin3xw4_res lin3xx7_law lin3xu0_row lin3h78_wide lin3e305_room lin3i12_fee lin3w11_rows lin3v13_scan lin3e9_unit lin3e659_bound lin3e570_row lin3e227_upper lin3e270_range lin3e584_row lin3xy0_row.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e41_tow lin3e20_zone lin3xu0_state lin3xv6_kind.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation floorR := lin3xz3_adic.floorR.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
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
 unfold lin3xz3_adic.floorR. clear. destruct j as [|[|z]];[change (k+7<8*(k+0)+72)|change (k+9<8*(k+1)+72)|change (lin3e270_range.span k (lin3e584_row.rowIndex z)<8*(k+S (S z))+72);unfold lin3e270_range.span,lin3e584_row.rowIndex];lia.
Qed.
Lemma far_date : (Z.of_nat (k+j+10)<=2^Z.of_nat (S j)*Z.of_nat (u-u/2))%Z.
Proof. replace (Z.of_nat (k+j+10)) with (Z.of_nat k+Z.of_nat j+10)%Z by (clear;lia). exact (lin3xz4_num.date_far k j K J5). Qed.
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
