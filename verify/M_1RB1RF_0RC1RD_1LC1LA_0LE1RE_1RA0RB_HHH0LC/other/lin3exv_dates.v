From L3 Require lin3xi2_spent lin3e786_test lin3e437_six lin3e554_source lin3e653_start lin3e653_find lin3e549_normal lin3e572_real lin3e572_depth lin3e41_fin lin3e566_law lin3e663_drift lin3f68_mark lin3xf5_mark lin3x92_cap lin3e35_kap lin3e42_fast lin3e305_room lin3h78_wide lin3i43_cut lin3i23_rows lin3w13_rootg lin3w11_mass lin3w07_sharp lin3e669_origin lin3e671_law lin3e668_law lin3e565_tail lin3e546_gate lin3e548_cut lin3e259_index lin3x05_guard lin3e659_bound lin3e570_row lin3e318_ratio lin3exv_law lin3exv_rows lin3exv_edge.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e570_row lin3e573_order lin3e659_bound lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows lin3exv_edge.
Import ListNotations.
Local Open Scope Z_scope.
Local Opaque lamT kapT tollL.
Unset Lia Cache.
Unset Nia Cache.
(* lin3exv_dates (worker FOUR).  THE IDENTITY AT THE DATES THE CHECKERS USE, and its siblings.
   extra_row    : a row at a date u = 0 mod 4 (price x) -> the next row's marker 0 at its ADDED date thirdLength u = (u-9)/4 is four times x
   extra_root   : root date C = 3 mod 4 (contact x) -> row two's marker 0 at its ADDED date finalCall C + 1 is four times x
   ordinary_row : at its ORDINARY last date thirdLength u - 1 the next row's marker 0 is at most 2 X, for every u (the row's price at u-1 is under 1/4 X): no test needed
   ordinary_root: same for row two at finalCall C
   after_paid   : an unpaid price over 1/4 X at an even date is paid one date later, and with two markers to spare *)
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation contact := lin3x05_guard.contact.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Lemma quarter u : (u mod 4=0)%nat -> (12<=u)%nat -> exists t,(3<=t)%nat /\ u=(4*t)%nat /\ (u/2)%nat=(2*t)%nat /\ thirdLength u=(t-3)%nat.
Proof.
 intros M U. exists (u/4)%nat. pose proof (Nat.div_mod u 4 ltac:(lia)) as E. rewrite M in E. set (t:=(u/4)%nat) in *. clearbody t.
 assert (T:(3<=t)%nat) by lia. split;[exact T|]. split;[lia|]. split.
 - symmetry. apply (Nat.div_unique u 2 (2*t) 0);lia.
 - unfold lin3e565_tail.thirdLength. symmetry. apply (Nat.div_unique (u-9) 4 (t-3) 3);lia.
Qed.
Theorem extra_row k j d r d' r' u : (7<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (u mod 4=0)%nat -> (12<=u)%nat ->
 linked k (S j) (rowPrice d r u) (valueAt d' r' (thirdLength u) 0).
Proof.
 intros K R R' M U. destruct (quarter u M U) as (t & T & E & H & L). change (rowPrice d r u) with (valueAt d r u (u/2)). rewrite H,L,E. exact (row_linked k j d r d' r' t K R R' T).
Qed.
Theorem extra_root k d' r' : (7<=k)%nat -> isRow k 0 d' r' -> (rootDate k mod 4=3)%nat -> (12<=rootDate k)%nat ->
 linked k 0 (contact k) (valueAt d' r' (S (finalK k)) 0).
Proof.
 intros K R' M U. unfold lin3x05_guard.contact,lin3e259_index.markerAt,lin3e668_law.finalCall. cbv zeta.
 set (C:=rootDate k) in *. clearbody C. pose proof (Nat.div_mod C 4 ltac:(lia)) as E. rewrite M in E. set (t:=(C/4)%nat) in *. clearbody t.
 assert (T:(3<=t)%nat) by lia.
 assert (H:(2-2+(C+1)/2)%nat=(2*S t)%nat) by (symmetry;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique (C+1) 2 (2*S t) 0);lia).
 assert (L:S ((C-12)/4)=(S t-3)%nat) by (assert (Q:((C-12)/4)%nat=(t-3)%nat) by (symmetry;apply (Nat.div_unique (C-12) 4 (t-3) 3);lia);lia).
 rewrite H,L. replace C with (4*S t-1)%nat by lia. exact (root_linked k d' r' (S t) K R' ltac:(lia)).
Qed.
(* ---- the ordinary last date *)
Lemma safe_quarter k j d r h : (7<=k)%nat -> isRow k j d r -> safeN k j h -> 4*rowPrice d r h<=4^Z.of_nat (dP d).
Proof.
 intros K R S0. pose proof (lamT_ge (S j)) as L. pose proof (mass_up k j _ 4097 1024 K ltac:(lia) (lin3w11_rows.gain_nn _ h (h/2) L) S0) as M.
 pose proof (row_mass_at k j d r h (h/2)%nat R (half_le h)) as E. rewrite <-E in M. change (rowPrice d r h) with (valueAt d r h (h/2)). destruct R as (_ & _ & _ & Ep & _). rewrite Ep.
 pose proof (proj1 (kap_small k (S j) K)) as Kp. assert (X0:0<4^Z.of_nat (PL k (S (S j)))) by (apply Z.pow_pos_nonneg;lia).
 revert M L Kp X0. generalize (valueAt d r h (h/2)) (4^Z.of_nat (PL k (S (S j)))) (lamT (S j)) (kapT k (S j)). clear. intros x X l kp M L Kp X0.
 assert (A:(l-1)*(4097*x)<=(l-1)*(1024*X)) by lia. apply Z.mul_le_mono_pos_l in A;lia.
Qed.
Theorem ordinary_row k j d r d' r' h : (7<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (12<=h)%nat -> 4*rowPrice d r h<=4^Z.of_nat (dP d) ->
 valueAt d' r' (thirdLength (S h)-1) 0<=2*4^Z.of_nat (dP d').
Proof.
 intros K R R' H V. set (t:=(h/4)%nat). pose proof (Nat.div_mod h 4 ltac:(lia)) as E. fold t in E. pose proof (Nat.mod_upper_bound h 4 ltac:(lia)) as Rm.
 assert (T:(3<=t)%nat) by lia.
 assert (Q:(thirdLength (S h)-1)%nat=(t-3)%nat).
 { unfold lin3e565_tail.thirdLength. assert (Z:((S h-9)/4)%nat=(t-2)%nat) by (symmetry;apply (Nat.div_unique (S h-9) 4 (t-2) (h mod 4));lia). lia. }
 rewrite Q. pose proof (row_linked k j d r d' r' t K R R' T) as Lk.
 assert (Vu:valueAt d r (4*t) (2*t)<=rowPrice d r h).
 { change (rowPrice d r h) with (valueAt d r h (h/2)). apply mark_order;try lia.
   - exact (proj1 R).
   - unfold capital. rewrite (proj2 (proj2 (proj2 (proj2 R)))). exact (Z.lt_le_incl _ _ (massR_pos k j ltac:(lia))).
   - exact (half_le h).
   - apply (Nat.div_le_lower_bound h 2 (2*t));lia. }
 rewrite (proj1 (proj2 (proj2 (proj2 R)))) in V. rewrite (proj1 (proj2 (proj2 (proj2 R')))). exact (next_quarter k (S j) _ _ K Lk ltac:(lia)).
Qed.
Lemma cap_two k j d r : (7<=k)%nat -> isRow k j d r -> 2*4^Z.of_nat (dP d)<=AP (dP d).
Proof.
 intros K R. rewrite (proj1 (proj2 (proj2 (proj2 R)))),(lin3h78_wide.ap_form _ (regPL k (S (S j)) ltac:(lia))). pose proof (size_pow _ (size_ge k j K)). lia.
Qed.
(* the conjunct zeroT k (S j) ((U-9)/4-1) of cutT for every row above row two follows from safeT of the row below *)
Theorem ordinary_marker k j d r d' r' h : (7<=k)%nat -> isRow k j d r -> isRow k (S j) d' r' -> (20<=h)%nat -> safeN k j h ->
 (0<wideMarker d' r' (thirdLength (S h)-1))%nat.
Proof.
 intros K R R' H S0. apply lin3f68_mark.marker_pos.
 - apply Nat.div_str_pos. split;[lia|]. unfold lin3e565_tail.thirdLength. assert (3<=(S h-9)/4)%nat by (apply (Nat.div_le_lower_bound (S h-9) 4 3);lia). lia.
 - refine (Z.le_trans _ _ _ (ordinary_row k j d r d' r' h K R R' ltac:(lia) (safe_quarter k j d r h K R S0)) (cap_two k (S j) d' r' K R')).
Qed.
Lemma root_quarter k Q : (7<=k)%nat -> (Q<rootDate k)%nat -> 4*valueAt (lowD k 3) (due k 0) Q ((Q+1)/2)<=4^Z.of_nat (upperP k).
Proof.
 intros K H. pose proof (proj1 (lin3e547_product.full_limit k Q) (proj1 (lin3e671_law.root_date k K) Q H)) as F.
 assert (J:((Q+1)/2<=Q \/ Q=0)%nat) by (destruct Q as [|Q];[right;reflexivity|left;apply Nat.div_le_upper_bound;lia]).
 unfold increase,lin3e259_index.markerAt in F. cbv zeta in F. rewrite Nat.sub_diag,Nat.add_0_l in F.
 assert (J2:((Q+1)/2<=Q)%nat) by (destruct J as [J| ->];[exact J|apply le_n]).
 pose proof (root_mass_at k Q ((Q+1)/2)%nat K J2) as E. unfold gainAt in E. change (lamT 0) with lam2 in E. rewrite <-E in F.
 rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form in F. change (kapT k 0) with (kap2K k) in F. change (lam2-1) with 68317413375 in F.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 revert F D. generalize (valueAt (lowD k 3) (due k 0) Q ((Q+1)/2)) ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)). clear. intros. lia.
Qed.
Theorem ordinary_root k d' r' : (7<=k)%nat -> isRow k 0 d' r' -> (12<=rootDate k)%nat -> valueAt d' r' (finalK k) 0<=2*4^Z.of_nat (dP d').
Proof.
 intros K R' H. unfold lin3e668_law.finalCall. set (t:=(rootDate k/4)%nat). pose proof (Nat.div_mod (rootDate k) 4 ltac:(lia)) as E. fold t in E.
 pose proof (Nat.mod_upper_bound (rootDate k) 4 ltac:(lia)) as Rm. assert (T:(3<=t)%nat) by lia.
 replace ((rootDate k-12)/4)%nat with (t-3)%nat by (apply (Nat.div_unique (rootDate k-12) 4 (t-3) (rootDate k mod 4));lia).
 pose proof (root_linked k d' r' t K R' T) as Lk. pose proof (root_quarter k (4*t-1) K ltac:(lia)) as V.
 replace ((4*t-1+1)/2)%nat with (2*t)%nat in V by (apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);lia).
 rewrite (proj1 (proj2 (proj2 (proj2 R')))). exact (next_quarter k 0 _ _ K Lk V).
Qed.
Theorem ordinary_final k d' r' : (7<=k)%nat -> isRow k 0 d' r' -> (20<=rootDate k)%nat -> (0<wideMarker d' r' (finalK k))%nat.
Proof.
 intros K R' H. apply lin3f68_mark.marker_pos.
 - apply Nat.div_str_pos. split;[lia|]. unfold lin3e668_law.finalCall. apply (Nat.div_le_lower_bound (rootDate k-12) 4 2);lia.
 - exact (Z.le_trans _ _ _ (ordinary_root k d' r' K R' ltac:(lia)) (cap_two k 0 d' r' K R')).
Qed.
(* ---- one date after an unpaid even date *)
Lemma toll_ratio' k j : (7<=k)%nat -> AP (PL k (S (S j)))<tollL (PL k (S (S j))).
Proof. intro K. pose proof (lin3e318_ratio.toll_ratio _ (regPL k (S (S j)) ltac:(lia))) as TR. cbv zeta in TR. exact (proj1 (proj2 (proj2 TR))). Qed.
Theorem after_paid k j d r u : (7<=k)%nat -> isRow k j d r -> (u mod 2=0)%nat -> (4<=u)%nat -> 4^Z.of_nat (dP d)<=4*rowPrice d r u ->
 tollL (dP d)<=rowPrice d r (S u) /\ (wideMarker d r (S u)+2<=S u/2)%nat.
Proof.
 intros K R M U V. pose proof (Nat.div_mod u 2 ltac:(lia)) as E. rewrite M in E. set (i:=(u/2)%nat) in *.
 assert (H1:(S u/2)%nat=i) by (symmetry;apply (Nat.div_unique (S u) 2 i 1);lia). assert (I:(2<=i)%nat) by lia.
 change (rowPrice d r u) with (valueAt d r u (u/2)) in V. fold i in V. clearbody i.
 pose proof (row_mass_at k j d r u i R ltac:(lia)) as Eu. pose proof (proj1 (kap_small k (S j) K)) as Kp. pose proof (lam_big (S j)) as L. change (2^20) with 1048576 in L.
 pose proof (massR_pos k j ltac:(lia)) as Mp. pose proof R as (D & El & Ek & Ep & Em). rewrite Ep in V|-*.
 assert (G:gainAt (lamT (S j)) u i=muL (lamT (S j))^2*(lamT (S j)^2*(muL (lamT (S j))^Z.of_nat (i-2)*lamT (S j)^Z.of_nat (i-2)))).
 { unfold gainAt. replace (u-i)%nat with i by lia. replace (Z.of_nat i) with (2+Z.of_nat (i-2)) by lia. rewrite !Z.pow_add_r by lia. ring. }
 assert (G2:gainAt (lamT (S j)) (S u) (i-2)=lamT (S j)^5*(muL (lamT (S j))^Z.of_nat (i-2)*lamT (S j)^Z.of_nat (i-2))).
 { unfold gainAt. replace (Z.of_nat (S u-(i-2))) with (5+Z.of_nat (i-2)) by lia. rewrite !Z.pow_add_r by lia. ring. }
 set (g:=muL (lamT (S j))^Z.of_nat (i-2)*lamT (S j)^Z.of_nat (i-2)) in *.
 assert (g0:0<=g) by (unfold g,muL;apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia). rewrite G in Eu. clearbody g.
 assert (T:tollL (PL k (S (S j)))<=valueAt d r (S u) (i-2)).
 { rewrite <-Ep. apply (lin3i43_cut.toll_at d r (S u) (i-2) (massR k j) D);[rewrite Ep;exact (regPL k _ ltac:(lia))|rewrite El;exact (lamT_ge _)|rewrite El,Ek,Ep;exact (lin3i23_rows.all_constant k (S j) ltac:(lia))|lia|exact Em|].
   rewrite El,Ep,G2. assert (X0:0<4^Z.of_nat (PL k (S (S j)))) by (apply Z.pow_pos_nonneg;lia).
   revert Eu V L Kp Mp X0 g0. generalize (valueAt d r u i) (4^Z.of_nat (PL k (S (S j)))) (lamT (S j)) (kapT k (S j)) (massR k j). clear. intros x X l kp N Eu V L Kp Mp X0 g0.
   assert (W0:0<=l*l*(g*N)) by (apply Z.mul_nonneg_nonneg;[nia|apply Z.mul_nonneg_nonneg;lia]).
   assert (Mu:muL l*muL l<=16*(l*l)) by (unfold muL;nia).
   assert (W:(l-1)*X<=4*(16*(l*l)*(l*l*(g*N)))).
   { apply Z.le_trans with (4*(muL l*muL l*(l*l*(g*N)))).
     - replace (muL l*muL l*(l*l*(g*N))) with (muL l^2*(l^2*g)*N) by ring. rewrite <-Eu. assert ((l-1)*X<=(l-1)*(4*x)) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
     - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg_r;assumption. }
   replace (l^5*g*N) with (l*(l*l*(l*l*(g*N)))) by ring. replace (16*(l*X)) with (l*(16*X)) by ring. apply Z.mul_le_mono_nonneg_l;[lia|].
   assert (1024*X<=(l-1)*X) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 split.
 - change (rowPrice d r (S u)) with (valueAt d r (S u) (S u/2)). rewrite H1. refine (Z.le_trans _ _ _ T _). apply mark_order;try lia;[exact D|].
   unfold capital. rewrite Em. lia.
 - rewrite H1. pose proof (toll_ratio' k j K) as TR.
   destruct (lin3e663_drift.reached_bar d r (S u) (i-2) ltac:(rewrite H1;lia) ltac:(rewrite Ep;lia)) as [_ B]. lia.
Qed.
(* ---- the two cases of the extra visit, for row three after an unpaid row two, and for row two after an occupied root *)
Local Open Scope nat_scope.
Theorem three_total k : 7<=k -> lin3xi2_spent.zeroTwo k ->
 let d:=lin3e41_fin.d4K k 0 0 0 in let r:=lin3e566_law.thirdValue k 0 in let h:=thirdLength (lin3e653_start.horizonX k) in
 0<wideMarker d r h \/ spentMark d r h.
Proof.
 intros K Sp d r h. destruct Sp as (M & _ & Bg & _ & _ & _ & _ & _ & C5). cbv zeta in C5.
 pose proof (extra_row k 0 _ _ _ _ _ K (row_second k K) (row_third k K) M ltac:(clear - Bg;lia)) as Lk. fold d r h in Lk.
 assert (H2:2<=h) by (unfold h,lin3e565_tail.thirdLength;apply Nat.div_le_lower_bound;clear - Bg;lia).
 destruct (extra_total k 1 _ d r h K (row_third k K) H2 Lk) as [S0|G];[|left;apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|exact S0]|right;exact G].
 change (PL k 2) with (dP (secondD k)). assert (0<4^Z.of_nat (dP (secondD k)))%Z by (apply Z.pow_pos_nonneg;clear;lia). lia.
Qed.
Theorem two_total k : 7<=k -> rootDate k mod 4=3 -> 20<=rootDate k -> (contact k<=4*4^Z.of_nat (upperP k))%Z ->
 0<wideMarker (secondD k) (initialUpper k) (S (finalK k)) \/ spentMark (secondD k) (initialUpper k) (S (finalK k)).
Proof.
 intros K M C20 X4. pose proof (extra_root k _ _ K (row_second k K) M ltac:(lia)) as Lk.
 assert (H2:2<=S (finalK k)) by (unfold lin3e668_law.finalCall;assert (1<=(rootDate k-12)/4) by (apply Nat.div_le_lower_bound;lia);lia).
 destruct (extra_total k 0 _ _ _ _ K (row_second k K) H2 Lk) as [S0|G];[|left;apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|exact S0]|right;exact G].
 change (PL k 1) with (upperP k). assert (0<4^Z.of_nat (upperP k))%Z by (apply Z.pow_pos_nonneg;clear;lia). lia.
Qed.
