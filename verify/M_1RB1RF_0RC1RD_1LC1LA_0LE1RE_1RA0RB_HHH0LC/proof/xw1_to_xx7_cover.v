(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land
 e259_to_i38_budget e30_to_e40_chk e343_to_e695_law e38_to_e772_index e39_to_w08_pow e445_to_i49_final e450_to_xi2_site e491_to_e706_join
 e499_to_e512_hit e516_to_e715_compare e547_to_h17_limit e565_to_exv_law e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e697_to_h22_four
 e714_to_x04_gap e756_to_i22_rear e764_to_xy4_read e772_to_xu8_three e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj ex1_to_ya1_cond ex4_to_xt6_kid
 ex7_to_ya4_car2 exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f17_to_h93_rows f55_to_w32_cstop i12_to_w12_guards v18_to_w43_level w12_to_w14_rootg
 w22_to_xh1_guard w27_to_xt0_tall w41_to_xt7_root x12_to_yb7_date xd0_to_zg_restnum xe2_to_xs4_rows xi2_to_xt2_prod xq3_to_ya4_car3 xs7_to_xw4_visit
 xv4_to_ya4_high0 xw9_eight_to_top ya6_one_to_three.
From L3 Require lin3xv2_cover.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rM := lin3xu0_row.rM.
Local Notation rU := lin3xu0_row.rU.

Module lin3xw1_cover.
(* Two small facts for the child level: k >= 7, and the marker of an even date. *)
(* Root and row two together: the occupied root at C = 3 mod 4 reads row two one call later. *)
Import List lin3r_rules lin3e221_loop lin3e41_tow lin3e20_zone lin3e9_unit lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xw1_rows
 lin3xw1_two.
Local Opaque AP lin3e573_order.valueAt lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX
 lin3e653_start.horizonY.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Lemma k7d : 7<=k. Proof. clear -Kz. lia. Qed.

(* The root and row two. *)
Lemma even_marker c : c mod 2=0 -> lin3e259_index.markerAt 2 c=c/2.
Proof. intro E. unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq c 2) as D. rewrite E in D. cbn [Nat.sub Nat.add]. symmetry. apply (Nat.div_unique (c+1) 2 (c/2) 1);lia. Qed.

End Kid.
End lin3xw1_cover.

Module lin3xy1_near.
(* Row two's date is at least 5 below its deadline, from level 8 on.
   over_dead : at its deadline M = rM k 0 row two is over its ceiling already with marker 0 (the root is over its limit at rootDate k;
   lin3exv_edge.root_linked / four_between).
   five_back : a value at marker 0 of date M is at most the price at date M-5, whose (M-5)/2 markers are worth a factor over 2 each, as soon as M >= 1605
   (l = lamT 1 < 2^149).
   two_far : rU k 0 + 5 <= rM k 0 for every k >= 8. *)
Local Open Scope Z_scope.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation dM := lin3e41_tow.dM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation increase := lin3e547_product.increase.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation lamT := lin3e39_inst.lamT.
Theorem root_over k t : (6<=k)%nat -> (3<=t)%nat -> (rootDate k<=4*t-1)%nat -> dM (rD k 0)<valueAt (rD k 0) (rR k 0) (t-3) 0.
Proof.
 intros K T H. pose proof (lin3exv_edge.root_linked k (rD k 0) (rR k 0) t K (lin3xu0_row.row_is k 0 K ltac:(lia)) T) as Lk.
 destruct (lin3exv_edge.four_between k 0 _ _ K Lk) as [F _].
 pose proof (lin3xu0_row.row_money k 0 K) as M1. rewrite (lin3xu0_row.row_size k 0 K ltac:(clear - K;lia)) in M1.
 change (lin3e38_lvl.PL k (S (S 0))) with (lin3e20_zone.Pnx (lin3e38_lvl.PL k 1)) in M1. unfold lin3e20_zone.Pnx in M1.
 pose proof (lin3xv6_kind.tops (lin3e38_lvl.PL k 1) ltac:(exact (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))))) as Tp.
 set (U:=lin3e38_lvl.PL k 1) in *. set (X:=4^Z.of_nat U) in *.
 replace (4^Z.of_nat (4*U+8)) with (65536*X^4) in M1
   by (unfold X;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by (clear - T Tp U X;lia);replace (Z.of_nat 4*Z.of_nat U) with (Z.of_nat U*4) by (clear - U;lia);rewrite Z.pow_mul_r by (clear - U;lia);change (4^Z.of_nat 8) with 65536;ring).
 pose proof (proj1 (lin3exv_law.mm_big _ (lin3w11_mass.lam_big 0))) as Mb.
 set (x:=valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (4*t-1) (2*t)) in *.
 set (x':=valueAt (rD k 0) (rR k 0) (t-3) 0) in *. set (m:=lin3exv_law.mm (lamT 0)) in *. set (y:=dM (rD k 0)) in *.
 assert (X1:1<=X) by (unfold X;apply (Z.pow_le_mono_r 4 0);lia).
 assert (G:X<=8*x).
 { destruct (Z_le_gt_dec X (8*x)) as [G|G];[exact G|exfalso].
   destruct (lin3e671_law.root_date k K) as (_ & N). apply N. apply (lin3xw9_root.limit_down k _ (4*t-1) K H). apply lin3e547_product.full_limit.
   pose proof (lin3exv_rows.root_mass_at k (4*t-1)%nat (2*t)%nat K ltac:(lia)) as E. fold x in E.
   assert (I:increase (4*t-1)=gainAt (lamT 0) (4*t-1) (2*t)).
   { unfold lin3e547_product.increase,lin3e259_index.markerAt. cbv zeta. rewrite Nat.sub_diag,Nat.add_0_l.
     replace ((4*t-1+1)/2)%nat with (2*t)%nat by (apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);(clear - T X X1;lia)). reflexivity. }
   rewrite I,<-E. rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form. change (lin3e39_inst.kapT k 0) with (lin3e38_k2.kap2K k).
   change (lamT 0-1) with 68317413375. change (lin3e223_place.upperP k) with U. fold X.
   pose proof (Z.mod_pos_bound (X-(12*Z.of_nat U+16)) 4 ltac:(lia)) as D2. pose proof (Z.div_mod (X-(12*Z.of_nat U+16)) 4 ltac:(lia)) as D3.
   assert (x<=(X-(12*Z.of_nat U+16))/4) by lia. lia. }
 clearbody x x' m y X. clear H Lk Tp.
 assert (X4:X<=X^3) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 assert (C:(m-2)*(262144*X^3)*X<=(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_le_mono_nonneg_l;[(clear - Mb X1;nia)|(clear - G;lia)]).
 destruct (Z_lt_le_dec y x') as [L|L];[exact L|exfalso].
 assert (B:m*(x'+65*X)<=m*(16384*X^4+65*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (X^4) with (X^3*X) in B by ring. assert (D:65*X<=X^3*X) by (clear - C F L M1 Mb X1 X4;nia). clear - C D F L M1 Mb X1;nia.
Qed.
Theorem over_dead k : (8<=k)%nat -> dM (rD k 0)<valueAt (rD k 0) (rR k 0) (rM k 0) 0.
Proof.
 intro K. pose proof (proj1 (lin3xw9_top.top_safe k K)) as Dl. pose proof (lin3xw3_top.Lk_three (k-5) ltac:(lia)) as L3.
 change (rM k 0) with (S ((rootDate k-12)/4))%nat in *. set (c:=((rootDate k-12)/4)%nat) in *.
 replace (S c) with (c+4-3)%nat by (clear - c;lia). apply root_over;[lia|lia|].
 unfold c. pose proof (Nat.div_mod_eq (rootDate k-12) 4). pose proof (Nat.mod_upper_bound (rootDate k-12) 4 ltac:(lia)). lia.
Qed.
Lemma gain_five l M : 2<=l<2^149 -> (1605<=M)%nat -> gainAt l M 0<=gainAt l (M-5) ((M-5)/2).
Proof.
 intros (L & Lu) HM. set (j:=((M-5)/2)%nat). assert (J:(800<=j)%nat) by (unfold j;apply Nat.div_le_lower_bound;(clear - HM;lia)).
 assert (J2:(j<=M-5)%nat) by (unfold j;apply Nat.Div0.div_le_upper_bound;lia).
 unfold gainAt,lin3e27_geo.muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 replace (Z.of_nat (M-0)) with (5+Z.of_nat j+Z.of_nat (M-5-j)) by lia. rewrite !Z.pow_add_r by (clear - HM J j;lia).
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 assert (A:l^5<=2^Z.of_nat j).
 { apply (Z.le_trans _ ((2^149)^5));[apply Z.pow_le_mono_l;lia|]. rewrite <-Z.pow_mul_r by (clear;lia). apply Z.pow_le_mono_r;lia. }
 apply (Z.le_trans _ (2^Z.of_nat j*l^Z.of_nat j));[apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact A]|].
 rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. clear - HM L;lia.
Qed.
Lemma lam_one : 2<=lamT 1<2^149.
Proof. split;[vm_compute;discriminate|vm_compute;reflexivity]. Qed.
Theorem five_back k M : (6<=k)%nat -> (1605<=M)%nat -> valueAt (rD k 0) (rR k 0) M 0<=rowPrice (rD k 0) (rR k 0) (M-5).
Proof.
 intros K HM. change (rowPrice (rD k 0) (rR k 0) (M-5)) with (valueAt (rD k 0) (rR k 0) (M-5) ((M-5)/2)).
 pose proof (lin3xu0_row.row_is k 0 K ltac:(lia)) as R.
 pose proof (lin3exv_rows.row_mass_at k 0 _ _ M 0 R ltac:(lia)) as E1.
 pose proof (lin3exv_rows.row_mass_at k 0 _ _ (M-5) ((M-5)/2) R ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as E2.
 pose proof (gain_five (lamT 1) M lam_one HM) as G. pose proof (lin3w11_mass.massR_pos k 0 ltac:(lia)) as W. pose proof lam_one as L.
 revert E1 E2 G W L. generalize (lamT 1) (lin3w11_mass.massR k 0) (lin3e39_inst.kapT k 1) (gainAt (lamT 1) M 0) (gainAt (lamT 1) (M-5) ((M-5)/2)) (valueAt (rD k 0) (rR k 0) M 0) (valueAt (rD k 0) (rR k 0) (M-5) ((M-5)/2)).
 intros l w kp g g' v v' E1 E2 G W (L & _). assert (g*w<=g'*w) by (apply Z.mul_le_mono_nonneg_r;lia). destruct (Z_le_gt_dec v v') as [Q|Q];[exact Q|exfalso]. assert ((l-1)*(v'+1)<=(l-1)*v) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
Theorem two_far k : (8<=k)%nat -> (rU k 0+5<=rM k 0)%nat.
Proof.
 intro K. pose proof (proj1 (lin3xw9_top.top_safe k K)) as Dl. pose proof (lin3xw3_top.Lk_three (k-5) ltac:(lia)) as L3.
 pose proof (over_dead k K) as O. pose proof (five_back k (rM k 0) ltac:(clear - K;lia) ltac:(clear - Dl L3;lia)) as Fb.
 rewrite (lin3xu0_row.date_is k 0 ltac:(lia)). pose proof (lin3xw3_top.limit_most (rD k 0) (rR k 0) (rM k 0) (rM k 0-5) (Z.lt_le_trans _ _ _ O Fb)). clear - Dl H L3;lia.
Qed.
End lin3xy1_near.

Module lin3xx7_cover.
(* Two cases of a row that lin3xx7_state does not turn into a law.
   row_miss4 : a price between AP and the toll whose date is one below the deadline (row three or higher), or over 1066/100 tops, or at an even date
   within 11 P + 95 of 8 tops or in one of the two thin sets at 128/15 tops.
   row_high4 : a date 0 mod 4 with a price over 11/2 tops where either 15 A <= 352 tops, or the older word does not fit behind the short one (lowered
   charge over 26.66 tops).
   GoodX : a row has a state of lin3xx7_state. Later files named lin3xy4_... and lin3xz... treat the remaining cases. *)
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean
 lin3ya6_lcover lin3xx7_state.
Local Notation F1 := lin3f27_link.F1.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation LawF := lin3xx7_law.LawF.
Local Opaque lin3e227_upper.tollL lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_start.horizonX lin3e653_start.horizonY.
Definition row_miss4 k j : Prop := row_missL k j /\ ((1<=j /\ S (rU k j)=rM k j) \/ (1066*top k j<100*price k j)%Z \/ (rU k j mod 2=0 /\ (price k j<8*top k j+11*Z.of_nat (dP (rD k j))+95)%Z) \/
 (rU k j mod 2=0 /\ (100*price k j<867*top k j)%Z /\ (lin3xw4b_row.thinBelow k j \/ lin3xw4b_row.thinAbove k j))).
Definition row_high4 k j : Prop := row_high0 k j /\ ((15*chargeAt (dP (rD k j)) (price k j)<=352*top k j)%Z \/
 (3999*top k j<150*chargeAt (dP (rD k j)) (lin3xu2_core.lowered (dP (rD k j)) (if Z.leb (15*chargeAt (dP (rD k j)) (price k j)) (472*top k j) then 0 else 1) (price k j)))%Z).

(* One row and its state *)
Definition GoodX k j (st:xstate) : Prop := 13<=rU k j /\ match st with Old s => s=kindE k j /\ GoodE k j | Law Sl f => LawF k j Sl f /\ (rU k j mod 4=3 -> f=F1) end.
Lemma near_row k j : 8<=k -> S (rU k j)=rM k j -> 1<=j.
Proof. intros K E. destruct j as [|j];[exfalso;pose proof (lin3xy1_near.two_far k K);lia|lia]. Qed.
Lemma factX k j st : GoodX k j st -> xFact k j st.
Proof. destruct st as [s|Sl f];intros (_ & A & B);[subst s;exact (proj1 (proj2 (proj2 B)))|exact A]. Qed.
Section Cover.

End Cover.
End lin3xx7_cover.
