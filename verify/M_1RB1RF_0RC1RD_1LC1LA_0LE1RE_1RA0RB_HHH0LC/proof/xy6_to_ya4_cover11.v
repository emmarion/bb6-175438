(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e259_to_i38_budget e30_to_e40_chk e343_to_e695_law
 e38_to_e772_index e39_to_w08_pow e445_to_i49_final e450_to_xi2_site e516_to_e715_compare e565_to_exv_law e585_to_e684_depth e648_to_x93_return
 e649_to_ya6_rows e774_to_xf2_cut ex1_to_ya1_cond ex7_to_ya4_car2 exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f17_to_h93_rows x12_to_yb7_date
 xi2_to_xu0_walk xs7_to_xw4_visit xv4_to_ya4_high0 xw1_to_xx7_cover xw9_eight_to_top xx7_to_xy4_state xy4_to_zh5_dates xy6_prod_to_prod
 ya4_to_ya4_wide1 ya4_to_ze2_short.
From L3 Require lin3xy6_head.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rD := lin3xu0_row.rD.
Local Notation rM := lin3xu0_row.rM.

Module lin3xy6_cover.
(* A small bound on the dates of the child's rows (low_not). *)
Import lin3r_rules lin3e221_loop lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover lin3xx7_state lin3xw1_cover
 lin3ya4_cover6.
Local Opaque lin3e671_law.rootDate.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 1<=z.
Hypothesis K4 : k mod 4=0.
Let K : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma low_not j : j+5<=k -> 13<=rU k j.
Proof. intro J. pose proof (lin3xw3_low.no_low13 k z j Kz J). lia. Qed.
End Kid.
End lin3xy6_cover.

Module lin3xy7_far.
(* Every row is over its ceiling with marker 0 at its deadline, and what that says of a row one date before its deadline.
   up_zero : row j over its ceiling at a date U >= 12 -> row j+1 over its ceiling at marker 0 at thirdLength U.
   cut_over : every row is over its ceiling at its date (cut: by the date's definition; tied: by zero_over of the row).
   zero_over : every row j is over its ceiling with marker 0 at its deadline rM k j.
   near_low : a row whose date is one below its deadline has 3^(date/2) * dM < lamT (S j) * (price + 65 * 4^PL k (S j)): its deadline is under 2 log3 of
   its lambda (+ small).
   near_far : rows three and four (j = 1, 2) pay the toll when their date is one below their deadline (lamT 2, lamT 3 < 3^1680 / 64; untied dates are >=
   3361), k >= 9 (near_far9); at k = 8 by the dates. *)
Local Open Scope Z_scope.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation dM := lin3e41_tow.dM.
Local Notation dP := lin3e41_tow.dP.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation PL := lin3e38_lvl.PL.
Theorem up_zero k j U : (7<=k)%nat -> (S j+4<=k)%nat -> (12<=U)%nat ->
 dM (rD k j)<rowPrice (rD k j) (rR k j) U -> dM (rD k (S j))<valueAt (rD k (S j)) (rR k (S j)) (thirdLength U) 0.
Proof.
 intros K J U12 H. set (t:=((U+3)/4)%nat).
 assert (Tq:(U<=4*t /\ 3<=t /\ thirdLength U=t-3)%nat).
 { pose proof (Nat.div_mod (U+3) 4 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound (U+3) 4 ltac:(lia)). fold t in E. unfold thirdLength.
   assert (((U-9)/4)%nat=(t-3)%nat) by (symmetry;apply Nat.div_unique with ((U+3) mod 4)%nat;lia). lia. }
 destruct Tq as (Ut & T3 & Et). rewrite Et.
 pose proof (lin3exv_edge.row_linked k j _ _ _ _ t (PeanoNat.Nat.lt_le_incl _ _ K) (lin3xu0_row.row_is k j (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) (lin3xu0_row.row_is k (S j) (PeanoNat.Nat.lt_le_incl _ _ K) J) T3) as Lk.
 destruct (lin3exv_edge.four_between k (S j) _ _ (PeanoNat.Nat.lt_le_incl _ _ K) Lk) as [F _].
 pose proof (lin3xw7_link.price_mono k j U (4*t) (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) Ut) as Pm.
 change (rowPrice (rD k j) (rR k j) (4*t)) with (valueAt (rD k j) (rR k j) (4*t) (4*t/2)) in Pm. replace (4*t/2)%nat with (2*t)%nat in Pm by (apply Nat.div_unique with 0%nat;lia).
 destruct (lin3xw7_link.scales k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as (M1 & M2 & M3 & T & Mb & X1).
 set (X:=4^Z.of_nat (PL k (S (S j)))) in *. set (m:=lin3exv_law.mm (lamT (S j))) in *.
 set (x:=valueAt (rD k j) (rR k j) (4*t) (2*t)) in *. set (x':=valueAt (rD k (S j)) (rR k (S j)) (t-3) 0) in *.
 set (P:=Z.of_nat (dP (rD k j))) in *. set (y:=dM (rD k (S j))) in *.
 set (w:=dM (rD k j)) in *. set (q:=rowPrice (rD k j) (rR k j) U) in *. clearbody X m x x' P y w q.
 assert (G:X<=8*x) by lia.
 assert (X4:X<=X^3) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 assert (C:(m-2)*(262144*X^3)*X<=(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_le_mono_nonneg_l;[nia|lia]).
 destruct (Z_lt_le_dec y x') as [L|L];[exact L|exfalso].
 assert (B:m*(x'+65*X)<=m*(16384*X^4+65*X)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (X^4) with (X^3*X) in B by ring. assert (D:65*X<=X^3*X) by (clear - C F L M1 Mb X1 X4; nia). (clear - C D F L M1 M2 M3 Mb T X1; nia).
Qed.

Lemma date_big k j : (8<=k)%nat -> (j+5<=k)%nat -> (49<=rU k j)%nat.
Proof.
 intros K J. pose proof (lin3xw3_top.low_all k ltac:(lia) (lin3xw9_top.natlow k K) j J) as A. pose proof (lin3xw7_top.Lk_pos (k-5-j)). lia.
Qed.

Theorem zero_over k : (8<=k)%nat -> forall j,(j+5<=k)%nat -> dM (rD k j)<valueAt (rD k j) (rR k j) (rM k j) 0.
Proof.
 intro K. induction j as [|j IH];intro J;[exact (lin3xy1_near.over_dead k K)|].
 assert (Cj:dM (rD k j)<rowPrice (rD k j) (rR k j) (rU k j)).
 { destruct (lin3xu0_row.date_stop k j ltac:(lia)) as (_ & [E|O] & _);[|exact O].
   rewrite E. pose proof (IH ltac:(lia)) as V. pose proof (lin3xw7_link.zero_le k j (rM k j) ltac:(lia) ltac:(lia)). lia. }
 change (rM k (S j)) with (thirdLength (rU k j)). exact (up_zero k j (rU k j) ltac:(lia) ltac:(lia) ltac:(pose proof (date_big k j K ltac:(lia));lia) Cj).
Qed.

Theorem cut_over k j : (8<=k)%nat -> (j+5<=k)%nat -> dM (rD k j)<rowPrice (rD k j) (rR k j) (rU k j).
Proof.
 intros K J. destruct (lin3xu0_row.date_stop k j ltac:(lia)) as (_ & [E|O] & _);[|exact O].
 rewrite E. pose proof (zero_over k K j J) as V. pose proof (lin3xw7_link.zero_le k j (rM k j) ltac:(lia) ltac:(lia)). lia.
Qed.

(* one date before the deadline: the price against marker 0 at the deadline, exactly; mu = 4 l - 3 >= 3 l *)
Lemma gain_split l u : 3<=l -> gainAt l (S u) 0*(3^Z.of_nat (u/2)*l^Z.of_nat (u/2))<=l*gainAt l u (u/2)*l^Z.of_nat (u/2).
Proof.
 intro L. unfold gainAt,lin3e27_geo.muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l,Nat.sub_0_r.
 set (h:=(u/2)%nat). assert (Hu:(h<=u)%nat) by (unfold h;apply Nat.Div0.div_le_upper_bound;lia).
 replace (Z.of_nat (S u)) with (Z.of_nat (u-h)+Z.of_nat h+1) by lia. rewrite !Z.pow_add_r,Z.pow_1_r by lia.
 assert (A:3^Z.of_nat h*l^Z.of_nat h<=(4*l-3)^Z.of_nat h) by (rewrite <-Z.pow_mul_l;apply Z.pow_le_mono_l;lia).
 assert (B0:0<=l^Z.of_nat (u-h)) by (apply Z.pow_nonneg;lia). assert (B1:0<=l^Z.of_nat h) by (apply Z.pow_nonneg;lia).
 assert (B2:0<=3^Z.of_nat h) by (apply Z.pow_nonneg;lia).
 assert (C:l*(l^Z.of_nat (u-h)*l^Z.of_nat h)*(3^Z.of_nat h*l^Z.of_nat h)<=l*(l^Z.of_nat (u-h)*l^Z.of_nat h)*((4*l-3)^Z.of_nat h))
   by (apply Z.mul_le_mono_nonneg_l;[nia|exact A]).
 nia.
Qed.

Theorem near_low k j : (8<=k)%nat -> (j+5<=k)%nat -> S (rU k j)=rM k j ->
 3^Z.of_nat (rU k j/2)*dM (rD k j)<lamT (S j)*(rowPrice (rD k j) (rR k j) (rU k j)+65*4^Z.of_nat (PL k (S j))).
Proof.
 intros K J Nr. set (u:=rU k j) in *. pose proof (lin3xu0_row.row_is k j ltac:(clear - K;lia) ltac:(clear - J;lia)) as R.
 pose proof (lin3exv_rows.row_mass_at k j _ _ (S u) 0 R ltac:(lia)) as E0.
 pose proof (lin3exv_rows.row_mass_at k j _ _ u (u/2) R ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as E1.
 pose proof (lin3exv_rows.kap_small k (S j) ltac:(lia)) as Kp. pose proof (lin3w11_mass.lam_big (S j)) as Lb. pose proof (lin3w11_mass.massR_pos k j ltac:(lia)) as W.
 pose proof (zero_over k K j J) as Ov. rewrite <-Nr in Ov. fold u in Ov.
 pose proof (gain_split (lamT (S j)) u ltac:(lia)) as G.
 change (rowPrice (rD k j) (rR k j) u) with (valueAt (rD k j) (rR k j) u (u/2)).
 assert (H3:0<3^Z.of_nat (u/2)) by (apply Z.pow_pos_nonneg;lia). assert (Hl:0<lamT (S j)^Z.of_nat (u/2)) by (apply Z.pow_pos_nonneg;(clear - Lb u;lia)).
 revert E0 E1 Kp Lb W Ov G H3 Hl. generalize (lamT (S j)) (lin3w11_mass.massR k j) (lin3e39_inst.kapT k (S j)) (gainAt (lamT (S j)) (S u) 0) (gainAt (lamT (S j)) u (u/2))
   (valueAt (rD k j) (rR k j) (S u) 0) (valueAt (rD k j) (rR k j) u (u/2)) (3^Z.of_nat (u/2)) (lamT (S j)^Z.of_nat (u/2)) (65*4^Z.of_nat (PL k (S j))) (dM (rD k j)).
 intros l w kp g0 g1 v0 v1 a b E y E0 E1 Kp Lb W Ov G H3 Hl.
 (* (l-1) v0 + kp = g0 w, (l-1) v1 + kp = g1 w, g0 a b <= l g1 b, 0 <= kp <= (l-1) E *)
 assert (S1:(g0*(a*b))*w<=(l*g1*b)*w) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (K0:0<=kp*(a*b)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (S2:((l-1)*v0)*(a*b)+kp*(a*b)<=(l*((l-1)*v1+kp))*b).
 { assert (Q0:((l-1)*v0+kp)*(a*b)=(g0*w)*(a*b)) by (rewrite E0;reflexivity). assert (Q1:l*((l-1)*v1+kp)*b=l*(g1*w)*b) by (rewrite E1;reflexivity).
   assert (Q2:(g0*w)*(a*b)=(g0*(a*b))*w) by ring. assert (Q3:l*(g1*w)*b=(l*g1*b)*w) by ring. assert (Q4:((l-1)*v0+kp)*(a*b)=((l-1)*v0)*(a*b)+kp*(a*b)) by ring. lia. }
 assert (S3:((l-1)*v0*a)*b<=(l*((l-1)*v1+kp))*b) by (clear - E0 K0 Lb S2;nia).
 assert (S4:(l-1)*v0*a<=l*((l-1)*v1+kp)) by (apply (Z.mul_le_mono_pos_r _ _ b);lia).
 assert (S5:l*((l-1)*v1+kp)<=l*((l-1)*v1+(l-1)*E)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (S6:(l-1)*(v0*a)<=(l-1)*(l*(v1+E))) by nia.
 assert (S7:v0*a<=l*(v1+E)) by (apply (Z.mul_le_mono_pos_l _ _ (l-1));lia).
 assert (S8:a*y<a*v0) by (apply Z.mul_lt_mono_pos_l;lia). nia.
Qed.

(* rows three and four: their lambdas are far under 3^1680 *)
Lemma lam_three : lamT 2<=lamT 3 /\ 64*lamT 3<3^1680.
Proof. split;vm_compute;[discriminate|reflexivity]. Qed.

Lemma near_far9 k j : (9<=k)%nat -> (j+5<=k)%nat -> (1<=j<=2)%nat -> S (rU k j)=rM k j -> (lin3xv6_kind.rowToll k j<=lin3xv6_kind.price k j).
Proof.
 intros K J J12 Nr. pose proof (near_low k j ltac:(lia) J Nr) as N.
 pose proof (lin3xw3_top.untied_big k j ltac:(lia) (lin3xw9_top.natlow k ltac:(lia)) (lin3xw9_top.nat_up k K) J ltac:(lia)) as Ub.
 destruct (Z_le_gt_dec (lin3xv6_kind.rowToll k j) (lin3xv6_kind.price k j)) as [P|P];[exact P|exfalso].
 unfold lin3xv6_kind.rowToll,lin3xv6_kind.price in P.
 pose proof (proj1 (lin3xu0_row.row_reg k j ltac:(clear - K;lia) ltac:(clear - J;lia))) as Rs. pose proof (lin3h78_wide.toll_form _ Rs) as Tf.
 pose proof (lin3xu0_row.row_ceiling k j ltac:(lia)) as Ce. pose proof (lin3xu0_row.row_size k j ltac:(clear - K;lia) ltac:(clear - J;lia)) as Sz.
 pose proof (lin3xu0_row.row_wide k j ltac:(clear - K;lia) ltac:(clear - J;lia)) as Wd. pose proof (lin3xv6_kind.tops _ Wd) as T4.
 unfold lin3e586_gain.ceiling in Ce. rewrite Sz in Tf,Ce,T4,P.
 assert (Lm:lamT (S j)<=lamT 3).
 { destruct (Nat.eq_dec j 1) as [->|E];[exact (proj1 lam_three)|replace j with 2%nat by (clear - E J12; lia);(clear; lia)]. }
 assert (Pw:3^1680<=3^Z.of_nat (rU k j/2)) by (apply Z.pow_le_mono_r;[(clear; lia)|]; assert (1680<=rU k j/2)%nat by (apply Nat.div_le_lower_bound;(first [clear - Ub; lia | clear; lia | lia]));(clear - H; lia)).
 assert (Xs:65536*4^Z.of_nat (PL k (S j))<=4^Z.of_nat (PL k (S (S j)))).
 { change (PL k (S (S j))) with (lin3e20_zone.Pnx (PL k (S j))). unfold lin3e20_zone.Pnx. change 65536 with (4^8).
   rewrite <-Z.pow_add_r by (clear; lia). apply Z.pow_le_mono_r;(clear; lia). }
 pose proof (lin3w11_rows.size_pow _ (proj1 Rs)) as Sp. rewrite Sz in Sp.
 pose proof (cut_over k j ltac:(clear - K;lia) J) as Co.
 pose proof (lin3w11_mass.lam_big (S j)) as Lb. pose proof lam_three as (_ & L3). pose proof (Nat2Z.is_nonneg (PL k (S (S j)))) as Q0.
 assert (Y0:0<=4^Z.of_nat (PL k (S j))) by (apply Z.pow_nonneg;clear;lia).
 set (X:=4^Z.of_nat (PL k (S (S j)))) in *. set (Y:=4^Z.of_nat (PL k (S j))) in *. set (p:=rowPrice (rD k j) (rR k j) (rU k j)) in *.
 set (A:=3^Z.of_nat (rU k j/2)) in *. set (l:=lamT (S j)) in *. set (Q:=Z.of_nat (PL k (S (S j)))) in *.
 set (w:=dM (rD k j)) in *. set (T:=lin3e227_upper.tollL (PL k (S (S j)))) in *. set (B:=3^1680) in *. set (L:=lamT 3) in *.
 clearbody X Y p A l Q w T B L. clear -N Pw Sp Co Lb L3 Q0 Y0 Xs Tf Ce P Lm.
 pose proof (Z.mod_pos_bound (X-(12*Q+16)) 4 ltac:(lia)) as D2. pose proof (Z.div_mod (X-(12*Q+16)) 4 ltac:(lia)) as D3.
 assert (Dm:X<=5*w) by (clear -Ce Sp D2 D3 Q0;lia).
 assert (W0:0<=w) by (clear -Ce Sp D2 D3 Q0;lia).
 assert (Pp:p+65*Y<=12*X) by (clear -P Tf Xs Sp Q0 Y0;lia).
 assert (C1:B*X<=A*(5*w)) by (apply Z.mul_le_mono_nonneg;(clear - Ce Co D2 Dm L3 Lb Lm P Pw Tf;lia)).
 assert (C2:l*(p+65*Y)<=L*(12*X)) by (apply Z.mul_le_mono_nonneg;(clear - Ce Co D2 Lb Lm Pp Sp Y0;lia)).
 assert (C3:64*L*X<B*X) by (apply Z.mul_lt_mono_pos_r;lia).
 assert (C4:A*(5*w)=5*(A*w)) by ring. assert (C5:L*(12*X)=12*(L*X)) by ring. assert (C6:64*L*X=64*(L*X)) by ring.
 assert (C7:0<=L*X) by (apply Z.mul_nonneg_nonneg;lia). clear -N C1 C2 C3 C4 C5 C6 C7. lia.
Qed.

Theorem near_far k j : (8<=k)%nat -> (j+5<=k)%nat -> (1<=j<=2)%nat -> S (rU k j)=rM k j -> (lin3xv6_kind.rowToll k j<=lin3xv6_kind.price k j).
Proof.
 intros K J J12 E. destruct (Nat.eq_dec k 8) as [->|Ne];[exfalso|exact (near_far9 k j ltac:(lia) J J12 E)].
 destruct lin3xw9_top.dates8 as (A & B & C). assert (Q:(j=1 \/ j=2)%nat) by lia. destruct Q as [->| ->].
 - rewrite lin3xw9_eight.rM_S,A,B in E. discriminate E.
 - rewrite lin3xw9_eight.rM_S,B,C in E. discriminate E.
Qed.
End lin3xy7_far.

Module lin3ya4_cover10.
(* wide_carry : a row unpaid at a date 0 mod 4 with a price over 5.5 tops and 15 A <= 352 tops. *)
(* Unpaid at a date 0 mod 4, over 5.5 tops, charge at most 352/15 tops. *)
Import lin3r_rules lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover
 lin3xx7_state lin3xw1_cover lin3ya4_cover6.
Local Opaque lin3e671_law.rootDate.
Definition wide_carry (k j:nat) : Prop := row_high0 k j /\ (15*lin3e772_index.chargeAt (dP (rD k j)) (price k j)<=352*top k j)%Z.
Section Kid.

End Kid.
End lin3ya4_cover10.

Module lin3xy7_cover.
(* A row whose date is one before its deadline and whose price is under the toll is row five or higher: rows two, three and four are never so
   (lin3xy1_near.two_far, lin3xy7_far.near_far). *)
(* An unpaid row with date + 1 = deadline, row five and up (j >= 3). *)
Local Notation price := lin3xv6_kind.price.
Definition row_short (k j:nat) : Prop := 3<=j /\ S (rU k j)=rM k j /\ (price k j<lin3xv6_kind.rowToll k j)%Z.
(* Rows two, three and four with date + 1 = deadline pay the toll. *)

Lemma not_short k j : 8<=k -> j+5<=k -> j<3 -> S (rU k j)=rM k j -> (lin3xv6_kind.rowToll k j<=price k j)%Z.
Proof.
 intros K J G A. destruct j as [|j].
 - exfalso. pose proof (lin3xy1_near.two_far k ltac:(lia)). lia.
 - exact (lin3xy7_far.near_far k (S j) K J ltac:(lia) A).
Qed.
End lin3xy7_cover.

Module lin3ya4_cover11.
(* Every root of the child in one of the three kinds of lin3ya4_cover8.lowRoot8 (First without its seed gap; not First and full; not First and empty) is
   a lin3ya4_seed0.RootAt. *)
Import lin3r_rules lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover
 lin3xx7_state lin3xw1_cover lin3ya4_cover6.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lowRoot8 := lin3ya4_cover8.lowRoot8.
Local Opaque lin3e671_law.rootDate.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 1<=z.
Let Z1 : 1<=z := Z2.
Let K : 7<=k. Proof. clear -Kz. lia. Qed.
Theorem low_root : lowRoot8 k -> exists u m B f lo,lin3ya4_seed0.RootAt n0 u m B f lo.
Proof.
 intro T. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _). pose proof (lin3ya1_gaps.scale64 k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pk.
 destruct T as [(F & Ng)|(NF & [T|(Ev & XA)])].
 - destruct (lin3ya4_seed0.at_first n0 z Kz Pk C12 F Ng) as (B & f & R). do 5 eexists. exact R.
 - assert (Fl:lin3e696_last.rootFull k C) by (unfold lin3e696_last.rootFull;cbv zeta;rewrite lin3i08_join.root_scale;exact T).
   assert (M:C mod 4=1 \/ C mod 4=3).
   { destruct (lin3ya4_prop.mod4 C) as [M|[M|[M|M]]];[exfalso|left;exact M|exfalso|right;exact M].
     all:apply NF;left;unfold lin3e696_last.rootFull in Fl;cbv zeta in Fl;rewrite (lin3xw1_cover.even_marker n0 z) in Fl;[exact Fl|exact Kz|exact (Nat.lt_le_incl _ _ Z1)|].
     all:pose proof (Nat.div_mod_eq C 4) as D4;rewrite M in D4;symmetry.
     - apply (Nat.mod_unique C 2 (2*(C/4)) 0);[clear;lia|clear -D4;lia].
     - apply (Nat.mod_unique C 2 (2*(C/4)+1) 0);[clear;lia|clear -D4;lia]. }
   destruct (lin3ya4_seed0.at_full n0 z Kz Pk C12 NF Fl M) as (B & f & R). do 5 eexists. exact R.
 - destruct (lin3ya4_seed0.at_empty n0 z Kz Pk C12 (conj Ev XA)) as (B & f & R). do 5 eexists. exact R.
Qed.

End Kid.
End lin3ya4_cover11.
