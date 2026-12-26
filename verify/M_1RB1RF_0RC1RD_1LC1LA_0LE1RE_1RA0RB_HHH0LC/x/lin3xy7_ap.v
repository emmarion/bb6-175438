(* lin3xy7_ap, by hand (stage lin3xy7): THE CHILD READS AN ODD ROW PRICED FROM AP ON (the odd part of GAP_missL under 8 X), any row index, no bound on the date but 12.
   ap_date : an odd date, AP < price, 100 price <= 1066 X, date + 1 < deadline <= m, marker 0 alive at m - 1 -> lin3xv4_link.leanDate (lin3xv4_state.lean_date asked 8 X <= price, which leanDate does not use).
   ap_link : such a row is a link of the child (lin3xy6_walk.link) by lin3ya4_lean0.lean_read: the text of lin3xy6_walk.lean_link with ap_date in place of lean_date.
   On pinch / fold the same rows are lin3xx7_law.law_lean (under lin3xw4_row.rowDate).  What the child's row states (lin3xy6_rows.GoodK) would need to take them: see work/lin3xy7/NOTES.md.
   No level cap, no width, no test. *)
From L3 Require lin3xy6_walk lin3ya4_lean0 lin3xv4_link lin3xv4_visit lin3xu0_row lin3h78_wide lin3e305_room lin3i12_fee lin3ya2_lean lin3xv6_kind lin3e9_unit lin3xs6_z_f10_guard lin3xs6_z_f27_link lin3f27_link lin3e714_train lin3e570_row lin3e659_bound lin3e41_tow lin3e20_zone lin3w11_rows.
From Coq Require Import Arith ZArith Lia.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation dP := lin3e41_tow.dP.
Local Notation AP := lin3e9_unit.AP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.

Theorem ap_date k j m : 7<=k -> j+4<=k -> 12<=rU k j -> S (rU k j)<rM k j -> rU k j mod 2=1 ->
 (AP (dP (rD k j))<rowPrice (rD k j) (rR k j) (rU k j))%Z -> (100*rowPrice (rD k j) (rR k j) (rU k j)<=1066*4^Z.of_nat (dP (rD k j)))%Z ->
 rM k j<=m -> 0<wideMarker (rD k j) (rR k j) (m-1) -> lin3xv4_link.leanDate (rD k j) (rR k j) (rU k j) m (S j).
Proof.
 intros K J U12 Jm Od Lo Hi Lm Lm1. pose proof (lin3xu0_row.row_reg k j K J) as Rg. pose proof (proj1 Rg) as Rs0.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. assert (X0:(0<4^Z.of_nat (dP (rD k j)))%Z) by (apply Z.pow_pos_nonneg;lia).
 pose proof (lin3w11_rows.size_pow _ (proj1 Rs0)) as Sp.
 unfold lin3xv4_link.leanDate. cbv zeta.
 split;[exact Rg|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact (lin3xu0_row.row_ready k j K J ltac:(lia))|]. split;[lia|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[exact Lo|]. split;[exact Hi|]. split;[intro E;exfalso;clear -Od E;lia|]. split;[exact Lm1|].
 split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (lin3ya2_lean.row_clear k j (S (rU k j)) K J ltac:(lia) ltac:(lia)).
Qed.

Theorem ap_link k j mg fr lo hi : 7<=k -> j+4<=k -> 12<=rU k j -> S (rU k j)<rM k j -> rU k j mod 2=1 ->
 (AP (dP (rD k j))<rowPrice (rD k j) (rR k j) (rU k j))%Z -> (100*rowPrice (rD k j) (rR k j) (rU k j)<=1066*4^Z.of_nat (dP (rD k j)))%Z ->
 0<wideMarker (rD k j) (rR k j) (rM k j-1) -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx (dP (rD k j))+37)<=lo -> hi+rowGrow (rD k j) (rR k j) (rU k j) (rM k j)+4<=limit (dP (rD k j)) ->
 lin3xy6_walk.link mg (mg+1) (dP (rD k j)) (Pnx (dP (rD k j))) fr (lin3xv4_link.leanFront (rU k j)) lo hi (rowGrow (rD k j) (rR k j) (rU k j) (rM k j)) (lin3xv4_visit.leanRow (rD k j) (rR k j) (rU k j) (rM k j)).
Proof.
 intros K J U12 Jm Od Lo Hi Last R0 R1 Lw Hw q s Q H. pose proof (lin3xu0_row.row_wide k j K J) as Wd.
 exact (lin3ya4_lean0.lean_read _ _ _ _ (S j) (ap_date k j (rM k j) K J U12 Jm Od Lo Hi (le_n _) Last) mg fr q s R0 R1 ltac:(unfold Pnx in Lw;lia)
   ltac:(pose proof (Nat.le_0_l ((rM k j-S (rU k j))*(dP (rD k j)+3)));unfold Pnx in *;generalize dependent ((rM k j-S (rU k j))*(dP (rD k j)+3));intros;lia) ltac:(lia) H).
Qed.
