(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e259_to_i38_budget
 e307_to_xi2_seed e30_to_e40_chk e343_to_e695_law e38_to_e772_index e39_to_w08_pow e445_to_i49_final e648_to_x93_return e649_to_ya6_rows
 e714_to_x04_gap e772_to_xu8_three e774_to_xf2_cut e774_to_xy4_slot2 e786_to_v10_fold exv_to_exv_rows exv_to_yb1_paid f17_to_h93_rows
 i12_to_w12_guards v18_to_w43_level v18_to_xf4_cut w12_to_w14_rootg w22_to_xh1_guard w27_to_xt0_tall xd0_to_zg_restnum xe2_to_xs4_rows xi2_to_xt2_prod
 xs7_to_xw4_visit xv4_to_ya4_high0 xw1_to_xx7_cover xw9_eight_to_top xx7_to_xy4_state xy4_to_xz4_num xy4_to_ze1_read xy4_to_zh5_dates xz1_to_xz1_band
 xz1_to_xz4_law xz3_adic_to_inst ya6_one_to_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lawRow := lin3xx7_law.lawRow.

Module lin3xz4_cover.
(* A row's state or its gap, with no gap for prices over 10.66 X. row_miss6 = lin3xx7_cover.row_miss4 minus that case; row_stateH : every row j + 5 <= k
   of a level k >= 8 has a state or is in row_miss6 or row_edge. *)
(* lin3xx7_cover.row_miss4 without its case "price over 1066/100 tops". *)
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean
 lin3ya6_lcover lin3xx7_cover lin3xy4_state lin3xy4_cover.
Local Notation F1 := lin3f27_link.F1.
Local Opaque lin3e227_upper.tollL lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX
 lin3e653_start.horizonY.
Definition row_miss6 k j : Prop := row_missL k j /\ ((1<=j /\ S (rU k j)=rM k j) \/ (rU k j mod 2=0 /\ (price k j<8*top k j+11*Z.of_nat (dP (rD k j))+95)%Z) \/
 (rU k j mod 2=0 /\ (100*price k j<867*top k j)%Z /\ (lin3xw4b_row.thinBelow k j \/ lin3xw4b_row.thinAbove k j))).
Theorem row_stateH n0 j : let k:=level (S n0) in 8<=k -> j+5<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 (exists st,GoodY k j st) \/ row_miss6 k j \/ (1<=j /\ row_edge k j).
Proof.
 intros k K8 J Cb H. destruct (row_stateY n0 j K8 J Cb H) as [G|[(A & B)|G]];[left;exact G| |do 2 right;exact G]. fold k in A,B.
 assert (K:7<=k) by lia. assert (J4:j+4<=k) by lia. pose proof (missL_form k j A) as ((B1 & B2) & _). pose proof A as ((Lt & _) & _).
 destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [Ed|Ed];[right;left;exact (conj A (or_introl (conj (near_row k j K8 Ed) Ed)))|].
 destruct B as [B|[B|B]];[right;left;exact (conj A (or_introl B))| |right;left;exact (conj A (or_intror B))].
 left. pose proof (zero_low k j (PeanoNat.Nat.lt_le_incl _ _ K) J4 Cb H) as Z0. pose proof (lin3xy4_law.floor_of k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as F49. assert (Tp:(top k j=4^Z.of_nat (dP (rD k j)))%Z) by reflexivity. rewrite Tp in B.
 assert (X0:(0<4^Z.of_nat (dP (rD k j)))%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (Rd:lin3xy4_law.rowDate k j (rM k j)) by (split;[lia|split;[apply le_n|exact (saved_pos k j (rM k j-1) (PeanoNat.Nat.lt_le_incl _ _ K) J4 ltac:(lia) Z0)]]).
 assert (Fm:rU k j mod 4=3 -> lin3xv4_link.leanFront (rU k j)=F1) by (intro M3;unfold lin3xv4_link.leanFront;rewrite M3;reflexivity).
 pose proof (lin3xz4_law.law_high k j (PeanoNat.Nat.lt_le_incl _ _ K) J Rd ltac:(lia) B2) as L. eexists (Any false (fun b T=>lawRow k j (lin3xu0_state.lim k j b) _ T) (fun _=>_)).
 split;[lia|]. split;[exact (lin3xy4_rows.any_law n0 j _ _ (PeanoNat.Nat.lt_le_incl _ _ K) J4 L Fm)|]. split;[exact B2|discriminate].
Qed.
Section Cover.

End Cover.
End lin3xz4_cover.

Module lin3xz3_rowcov.
(* A row's state or its gap, with the even band below 8.67 X covered by lin3xz3_inst.band_law. row_miss8 : an unpaid row priced over AP with date + 1 =
   deadline. row_state8 : every row j + 5 <= k of a level k >= 8 has a state (GoodY), or is in row_miss8 or row_edge; lin3xz1_rows.edge_any treats both. *)
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean
 lin3ya6_lcover lin3xx7_cover lin3xy4_state lin3xy4_cover.
Local Opaque lin3e227_upper.tollL lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate
 lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Section Cover.

End Cover.
(* With the even band *)
Definition row_miss8 k j : Prop := row_missL k j /\ 1<=j /\ S (rU k j)=rM k j.
Theorem row_state8 n0 j : let k:=level (S n0) in 8<=k -> j+5<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 (exists st,GoodY k j st) \/ row_miss8 k j \/ (1<=j /\ row_edge k j).
Proof.
 intros k K8 J Cb H. destruct (lin3xz4_cover.row_stateH n0 j K8 J Cb H) as [G|[(A & B)|G]];[left;exact G| |do 2 right;exact G]. fold k in A,B.
 assert (K:7<=k) by lia. assert (J4:j+4<=k) by lia. pose proof (missL_form k j A) as ((B1 & B2) & _). pose proof A as ((Lt & _) & _).
 destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [Ed|Ed];[right;left;exact (conj A (conj (near_row k j K8 Ed) Ed))|]. left.
 assert (Tp:(top k j=4^Z.of_nat (dP (rD k j)))%Z) by reflexivity. rewrite Tp in B. pose proof (proj1 (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J4)) as Rs0. pose proof (lin3w11_rows.size_pow _ (proj1 Rs0)) as Sp.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (rD k j))) ltac:(lia) ltac:(lia)) as X0.
 assert (E:rU k j mod 2=0 /\ (100*price k j<867*4^Z.of_nat (dP (rD k j)))%Z).
 { destruct B as [(_ & B)|[(B & C)|(B & C & _)]];[exfalso;exact (Ed B)|split;[exact B|lia]|exact (conj B C)]. }
 destruct E as (Ev & Hi). pose proof (zero_low k j (PeanoNat.Nat.lt_le_incl _ _ K) J4 Cb H) as Z0. pose proof (lin3xy4_law.floor_of k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as F49.
 assert (Fm:rU k j mod 4=3 -> lin3xz3_band.bandFront (dP (rD k j)) (price k j) (rU k j)=lin3f27_link.F1) by (intro M3;exfalso;clear -M3 Ev;pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);lia).
 pose proof (lin3xz3_inst.band_law k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Ev B1 Hi (saved_pos k j (rM k j-1) (PeanoNat.Nat.lt_le_incl _ _ K) J4 ltac:(lia) Z0)) as L. eexists (Any false (fun b T=>lawRow k j (lin3xu0_state.lim k j b) _ T) (fun _=>_)).
 split;[lia|]. split;[exact (lin3xy4_rows.any_law n0 j _ _ (PeanoNat.Nat.lt_le_incl _ _ K) J4 L Fm)|]. split;[exact B2|discriminate].
Qed.
End lin3xz3_rowcov.
