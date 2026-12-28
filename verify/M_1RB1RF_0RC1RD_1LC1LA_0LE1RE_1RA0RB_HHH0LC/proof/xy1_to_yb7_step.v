(* 20 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e110_to_e766_turn e221_to_e308_gate e235_to_x75_room e237_to_xx0_contact e270_to_e615_leaf
 e318_to_i23_rows e38_to_e239_charge e39_to_w48_pow e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e494_to_h10_route e495_to_e498_short
 e556_to_i44_tape e573_to_e601_four e595_to_e595_mass e623_to_w03_size e724_to_xv5_poly e764_to_ya6_gone e772_bounds_to_bounds e774_to_xu9_res e9_to_e16_pi
 ex1_to_ya1_cond ex6u_to_xz5_up exv_to_zg_exit f57_to_xw7_clock f80_to_xv9_deep h17_to_x17_mark h90_to_h90_root h95_to_xx3_read v06_to_x47_face
 v20_to_ya5_stops x32_to_yb1_grow5 xb1_to_xy3_scan xe2_to_xy4_adic xv5_to_yb1_mroot xy2_to_xz1_pass xy4_to_xz6_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.

Module lin3xy1_one.
(* The rectangle certifies all visits through the cut. *)
Import lin3e565_seed.
Lemma path_rect d W x h q m :
 lin3x17_row.rowRect d W x (8+4*h+q) ((8+4*h+q)/2) ->
 q<=3 -> thirdDate h+q<=m -> lin3xy2_rows.path d (x 0) h (thirdDate h+q) m.
Proof.
 intros R Q L. split;[lia|]. split;[lia|]. split;[exact (proj1 (proj2 R))|]. split.
 - intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W x _ _ R j);
   pose proof (Nat.div_mod_eq (8+4*h+q) 2);
   pose proof (Nat.mod_upper_bound (8+4*h+q) 2 ltac:(lia));lia.
 - intros a Ha. unfold thirdDate in Ha.
   apply (lin3ex6u_c_h50_bridge.rect_fund d W x _ _ R a);[lia|apply Nat.Div0.div_le_mono;lia].
Qed.
End lin3xy1_one.

Module lin3xy1_kind.
(* The numbers that decide the kind of each row of the line from its date: prices at the row's own marker (price_ok, Px2, Px) and marker 0 at the last
   date (zero_two, zero_row). *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e41_tow.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lG := lin3yb1_date.lG.
Local Notation sl := lin3yb1_date.sl.
Local Opaque lin3h22_values.amountAt.
Section Kind.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation h2x := (lin3yb1_date.h2 (level n) m).
Local Notation q2 := (lin3yb1_date.s2 (level n) m).
Local Notation Hf := (lin3yb1_date.hf (level n) m).
Local Notation qf := (lin3yb1_date.sf (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.lU ka m (ka-5)=49.
Hypothesis NT : U 0<m.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let K9 : 9<=ka. Proof. clear - K. lia. Qed.
Let low := lin3yb1_kind.low n m K Tp.
Let date_of := lin3yb1_kind.date_of n m K Tp NT.
Lemma row_mj j : Mj j=D (S j). Proof. exact (lin3yb1_date.row_dead ka m j). Qed.
Let Ch := lin3yb1_kind.Ch n m K Tp NT.
Let base2 := lin3yb1_kind.base2 n m K Lim.
(* One date before the row's date the price at the row's own marker is under the ceiling, at every slot. *)
Lemma price_ok i : i+5<=ka -> (lG ka i (8+4*thirdLength (U i)+sl (U i)) ((8+4*thirdLength (U i)+sl (U i))/2)<16336*threshold ka (S i))%Z.
Proof.
 intro I. destruct (date_of i I) as (E & Q). apply lin3yb1_date.ok_mass. apply (proj2 (proj2 (lin3yb1_date.date_line ka m i))). unfold thirdDate in E. lia.
Qed.
Lemma Px2 : (lG ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.U2 h2x q2/2)<16336*threshold ka 1)%Z.
Proof. exact (price_ok 0 ltac:(lia)). Qed.
Lemma Px j : j<=M -> (lG ka (S j) (lin3ex6u_y01h_rows.Uf Hf qf j) (lin3ex6u_y01h_rows.Uf Hf qf j/2)<16336*threshold ka (S (S j)))%Z.
Proof. intro J. exact (price_ok (S j) ltac:(lia)). Qed.
Lemma row_top : M+5<=ka. Proof. clear - K. lia. Qed.
Definition Rect := lin3xy1_rect.rects n M m h2x q2 Hf qf K row_top Lim Ch Px2 Px.
Definition Two := lin3xy1_rect.rect_down n M m h2x q2 Hf qf K row_top Lim Ch Px2.
Lemma base_row j : j<=M -> lin3e27_geo.vL (lamT (S (S j))) (kapT ka (S (S j))) (xs j 0)=lin3ex6u_y01h_rows.rowW ka j.
Proof.
 intro J. pose proof (lin3i40_toll.base_mass _ _ _ _ _ (Rect j J)) as B. destruct (lin3xg2_rows.coords n j) as (El & Ek & _). rewrite El,Ek in B. exact B.
Qed.
Lemma zero_two : (valueAt d2 amK m 0<=AP (dP d2))%Z.
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). rewrite Ep. apply (lin3yb1_zero.cap_root ka m _ ltac:(clear - K;lia) (Lim (4*m+11) (le_n _))).
 exact (lin3yb1_rect.scaled_value ka 0 d2 amK m 0 _ (proj1 Two) El Ek base2 (lin3x12_line.line_two ka K7) (Nat.le_0_l _)).
Qed.
Lemma zero_row j : j<=M -> (valueAt (ds j) (xs j 0) (Mj j-1) 0<=AP (dP (ds j)))%Z.
Proof.
 intro J. destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). rewrite Ep. rewrite row_mj. change (D (S j)) with (thirdLength (U j)).
 set (u:=U j). pose proof (low j ltac:(lia)) as L. fold u in L. set (t:=(u-1)/4).
 assert (T3:3<=t) by (unfold t;apply (Nat.div_le_lower_bound _ 4 3);lia).
 assert (E:thirdLength u-1=t-3) by (unfold lin3e565_tail.thirdLength,t;pose proof (Nat.div_mod_eq (u-1) 4);pose proof (Nat.mod_upper_bound (u-1) 4 ltac:(clear;lia));
   pose proof (Nat.div_mod_eq (u-9) 4);pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(clear;lia));(clear - H H0 H1 H2 K9 L u;lia)).
 rewrite E. assert (Ok:lin3yb1_date.lOk ka j (4*t)=true) by (apply (proj2 (proj2 (lin3yb1_date.date_line ka m j)));fold u;unfold t;pose proof (Nat.mul_div_le (u-1) 4);lia).
 destruct j as [|j'].
 - destruct (lin3i43_rows.coord2 ka 80 80 0) as (El2 & Ek2 & _).
   exact (lin3yb1_kind.zero_dk ka 0 d2 amK _ (ds 0) (xs 0 0) _ t K7 (proj1 Two) El2 Ek2 base2 (lin3x12_line.line_two ka K7) (proj1 (Rect 0 J)) El Ek (base_row 0 J) (lin3xg2_rows.row_mass n K 0) T3 Ok).
 - destruct (lin3xg2_rows.coords n j') as (El1 & Ek1 & _).
   exact (lin3yb1_kind.zero_dk ka (S j') (ds j') (xs j' 0) _ (ds (S j')) (xs (S j') 0) _ t K7 (proj1 (Rect j' ltac:(lia))) El1 Ek1 (base_row j' ltac:(lia)) (lin3xg2_rows.row_mass n K j')
     (proj1 (Rect (S j') J)) El Ek (base_row (S j') J) (lin3xg2_rows.row_mass n K (S j')) T3 Ok).
Qed.
End Kind.
End lin3xy1_kind.

Module lin3yb1_four.
(* Row two's marker 0 at S m, when the root has remainder 3 (C = 4m+15). *)
Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_tow lin3e223_place lin3e573_order lin3e9_unit lin3w11_mass lin3exv_edge.
Local Open Scope Z_scope.
Local Opaque lamT kapT.
Theorem two_spent k m d r W : (7<=k)%nat -> lin3yb1_own.rootC k=(4*m+15)%nat -> LvD d -> dlam d=lamT 1 -> dkap d=kapT k 1 -> dP d=PL k 2 -> vL (lamT 1) (kapT k 1) r=W -> 16336*W=massR k 0 -> (1<=m)%nat ->
 lin3yb1_root.rootX k<=15*4^Z.of_nat (upperP k) -> valueAt d r (S m) 0<=AP (dP d) \/ spentMark d r (S m).
Proof.
 intros K EC D El Ek Ep B Em M1 C.
 pose proof (lin3yb1_rect.scaled_value k 0 d r (S m) 0 W D El Ek B Em ltac:(lia)) as E'.
 refine (extra_case k 0 (lin3yb1_root.rootX k) d r (S m) ltac:(lia) Ep _ C).
 unfold lin3yb1_root.rootX. rewrite EC. replace (4*m+15)%nat with (4*S m+11)%nat by lia.
 exact (proj1 (lin3yb1_zero.root_link k (S m) _ ltac:(lia) E')).
Qed.
End lin3yb1_four.

Module lin3xy1_kind2.
(* Row two of the line visited once more: its marker 0 at the added date is saved or gone (four_two). *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lU := lin3yb1_date.lU.
Local Opaque lin3h22_values.amountAt.
Section Kind.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation U := (lU (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Hypothesis K : 9<=ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.lU ka m (ka-5)=49.
Hypothesis NT : U 0<m.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Hypothesis EC : lin3yb1_own.rootC ka=4*m+15.
Hypothesis X15 : (lin3yb1_root.rootX ka<=15*4^Z.of_nat (upperP ka))%Z.
Let Two := lin3xy1_kind.Two n m K Lim Tp NT.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Lemma four_two : (valueAt d2 amK (S m) 0<=AP (dP d2))%Z \/ lin3exv_edge.spentMark d2 amK (S m).
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep).
 exact (lin3yb1_four.two_spent ka m d2 amK _ K7 EC (proj1 Two) El Ek Ep base2 (lin3x12_line.line_two ka K7) ltac:(lia) X15).
Qed.
End Kind.
End lin3xy1_kind2.

Module lin3xy2_step.
(* One line step with the rows given as a map of the free tail. rootLawM : a root law with the word before (M) and after (M1) the root's own visits;
   law_map: every root law is one. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3ya7_step lin3xy2_mid lin3b2_rle.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Definition rootLawM := lin3ya7_step.rootLawOn.
Theorem law_map n m CR h Br f M : rootLaw n m CR h Br f -> rootLawM n m CR h Br f M M.
Proof.
 intros (A & B & C & W & F). exact (conj A (conj B (conj C (conj (fun n X=>W n (M X)) F)))).
Qed.
(* The rows' side: a walk depends only on the values of the map. *)

Definition rowsGivenM (N m CR QE:nat) (Ok:(list run->list run)->(list run->list run)->Prop) (Fr:lin3f27_link.front->Prop) : Prop := exists B B1 gr,
 midOrbitM N m 80 B /\ Ok B B1 /\
 gr+(rowGrow (d0 N) (r0 N) CR (S QE)+rootSlack N)<=8*topT N (N-3) /\
 (forall f0,Fr f0 -> exists out b,lin3xv4_link.stackRead (Pnx (upn N)) true b N gr f0 out B1).
End lin3xy2_step.

Module lin3xy2_low.
(* Row two under the low root (cut remainder 3, first date unpaid and low): the root visits row two once more. M is the word before that visit, M1 the
   word after it. *)
Import Znumtheory Zpow_facts lin3r_rules lin3e20_zone lin3b2_rle.
Local Open Scope nat_scope.
Local Notation walks := lin3e672_lean.walks.
Definition visitedMap (P:nat) (x:Z) (M M1:list run->list run) : Prop := forall X,exists w T,walks P x [] (M X) w T /\ runsZ P w T=M1 X.
End lin3xy2_low.

Module lin3yb1_ckind.
(* A carry leaves marker zero of the row above saved or spent at its deadline. *)
Import Znumtheory Zpow_facts lin3e41_tow lin3e35_kap.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation spentMark := lin3exv_edge.spentMark.
Theorem next_mark k i d r W d' r' W' t : 7<=k -> LvD d -> dlam d=lamT (S i) -> dkap d=kapT k (S i) -> dP d=PL k (S (S i)) -> lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) r=W -> (16336*W=lin3w11_mass.massR k i)%Z ->
 LvD d' -> dlam d'=lamT (S (S i)) -> dkap d'=kapT k (S (S i)) -> dP d'=PL k (S (S (S i))) -> lin3e27_geo.vL (lamT (S (S i))) (kapT k (S (S i))) r'=W' -> (16336*W'=lin3w11_mass.massR k (S i))%Z ->
 5<=t -> (valueAt d r (4*t) (2*t)<=15*4^Z.of_nat (dP d))%Z -> (valueAt d' r' (t-3) 0<=AP (dP d'))%Z \/ spentMark d' r' (t-3).
Proof.
 intros K D El Ek Ep B Ma D' El' Ek' Ep' B' Ma' T C.
 pose proof (lin3yb1_rect.scaled_value k i d r (4*t) (2*t) W D El Ek B Ma ltac:(lia)) as E.
 pose proof (lin3yb1_rect.scaled_value k (S i) d' r' (t-3) 0 W' D' El' Ek' B' Ma' ltac:(lia)) as E'.
 rewrite Ep in C. exact (lin3exv_edge.extra_case k (S i) _ d' r' (t-3) ltac:(lia) Ep'
   (lin3yb1_zero.row_link k i t _ _ K ltac:(lia) E E') C).
Qed.
End lin3yb1_ckind.

Module lin3xy2_kind.
(* The line's decks have the width and the residue of the decks of the other levels. *)
Import Znumtheory Zpow_facts lin3e41_tow lin3e35_kap.
Local Open Scope nat_scope.
Lemma deck_two k a b c : dh (lin3e41_fin.d3K k a b c)=dh (lin3xu0_row.rD k 0) /\ dc (lin3e41_fin.d3K k a b c)=dc (lin3xu0_row.rD k 0).
Proof. split;cbv [lin3xu0_row.rD lin3e437_six.secondD lin3e41_fin.d3K dh dc];reflexivity. Qed.
Lemma deck_row k j : dh (dscG k j)=dh (lin3xu0_row.rD k (S j)) /\ dc (dscG k j)=dc (lin3xu0_row.rD k (S j)).
Proof.
 destruct j as [|z];[split;cbv [lin3xu0_row.rD lin3i31_tower.dscG lin3h36_four.e4 lin3e41_fin.d4K dh dc];reflexivity|].
 rewrite (lin3xg2_orbit.row_profile k z). split;reflexivity.
Qed.
End lin3xy2_kind.

Module lin3yb1_kindA.
(* Row facts and the single request shared by every slot on the line. *)
(* The facts of one row *)
Import Individual62 lin3e221_loop lin3e41_tow lin3xy2_rows.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation sl := lin3yb1_date.sl.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Opaque lin3h22_values.amountAt.
Definition rowFacts (n m i:nat) (d:ldat) (W:Z) (xs:nat->Z) : Prop :=
 let ka:=level n in let r:=xs 0 in let u:=lU ka m i in let D:=lM ka m i in let h:=thirdLength u in let q:=sl u in
 (dlam d=lamT (S i) /\ dkap d=kapT ka (S i) /\ dP d=PL ka (S (S i))) /\
 lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2) /\ (lin3e318_three.rapid d /\ lin3e695_drop.linedUp d /\ lin3e579_class.compatible d) /\
 (dh d<=4*ka+20 /\ (dM d<=lin3yb1_date.lCeil ka i)%Z) /\ (lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W /\
  (16336*W=lin3w11_mass.massR ka i)%Z) /\
 lin3yb7_ready.dateOK ka (S i) u /\ (valueAt d r (D-1) 0<=AP (dP d))%Z /\
 (dh d=dh (lin3xu0_row.rD ka i) /\ dc d=dc (lin3xu0_row.rD ka i)).
(* The window that a row needs. *)
Definition markR (d:ldat) (r:Z) (D:nat) : Prop := (valueAt d r D 0<=AP (dP d))%Z \/ spentMark d r D.
(* The previous row asks for an extra visit. If the dates tie,
   that visit is the first turn and must itself pay the toll. *)
Definition extra k m i d r :=
 let u:=lU k m i in let D:=lM k m i in
 markR d r D /\ (u=D -> (lin3e227_upper.tollL (lin3yb1_date.lSz k i)<=lin3yb1_date.lP k i u)%Z).
Definition carryT n m i :=
 let k:=level n in let ds:=dscG k in let d2:=lin3e41_fin.d3K k 80 80 0 in
 S i+5<=k /\ extra k m (S i) (ds i) (lin3i27_grow.baseT n d2 ds i).

Definition rowLaw n m cy i := forall d W xs,rowFacts n m i d W xs ->
 let k:=level n in let u:=lU k m i in forall b,(b=true -> extra k m i d (xs 0)) ->
 lineRow cy b d (xs 0) (thirdLength u) u (lM k m i).

(* the money of the decks of the line *)
Lemma row_ceil n j : (dM (lin3i31_tower.dscG (level n) j)<=lin3yb1_date.lCeil (level n) (S j))%Z.
Proof.
 destruct j as [|j].
 - apply Z.le_refl.
 - rewrite (lin3xg2_orbit.row_profile (level n) j). apply Z.le_refl.
Qed.
Section Kind.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Hypothesis K : 9<=ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.lU ka m (ka-5)=49.
Hypothesis NT : U 0<m.
(* The row kinds *)

Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Two := lin3xy1_kind.Two n m K Lim Tp NT.
Let Rect := lin3xy1_kind.Rect n m K Lim Tp NT.
Let row_mj := lin3yb1_kind.row_mj n m.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Let EMk := lin3yb1_kind.EM n K.
Let Dok i : i+5<=ka -> lin3yb7_ready.dateOK ka (S i) (U i).
Proof. intro I. apply lin3yb7_ready.date_top;[exact K7|exact I|]. rewrite Tp. apply le_n. Qed.
Lemma facts_row j : j<=M -> rowFacts n m (S j) (ds j) (lin3ex6u_y01h_rows.rowW ka j) (xs j).
Proof.
 intro J. pose proof (row_mj j) as Emj. pose proof EMk as EM.
 destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). destruct (lin3xg2_orbit.facts_row n M K EM j J) as (_ & Ra & Li & Co & Dh). pose proof (Rect j J) as R.
 pose proof (Dok (S j) ltac:(lia)) as Big.
 pose proof (lin3xy1_kind.zero_row n m K Lim Tp NT j J) as Ze. rewrite Emj in Ze.
 unfold rowFacts. cbv zeta. split;[exact (conj El (conj Ek Ep))|]. split;[exact R|]. split;[exact (conj Ra (conj Li Co))|].
 split;[exact (conj Dh (row_ceil n j))|]. split;[exact (conj (lin3xy1_kind.base_row n m K Lim Tp NT j J)
  (lin3xg2_rows.row_mass n K j))|].
 split;[exact Big|]. split;[exact Ze|]. exact (lin3xy2_kind.deck_row ka j).
Qed.
Lemma facts_two : rowFacts n m 0 d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u).
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep).
 assert (Ed:D 0=S m) by reflexivity. pose proof (Dok 0 ltac:(lia)) as Big.
 assert (Ze:(valueAt d2 amK (D 0-1) 0<=AP (dP d2))%Z) by (rewrite Ed;replace (S m-1) with m by (clear;lia);exact (lin3xy1_kind.zero_two n m K Lim Tp NT)).
 assert (Bw:lin3e27_geo.vL (lamT 1) (kapT ka 1) amK=lin3h32_rows.W2 ka).
 { rewrite lin3h87_two.unit_two. exact base2. }
 assert (Ma:(16336*lin3h32_rows.W2 ka=lin3w11_mass.massR ka 0)%Z) by (rewrite lin3h87_two.unit_two;exact (lin3x12_line.line_two ka K7)).
 unfold rowFacts. cbv zeta. split;[exact (conj El (conj Ek Ep))|]. split;[exact Two|].
 split;[exact (conj (lin3xg2_orbit.two_rapid n K) (conj (lin3i37_inst.lined_d3 ka 80 80 0 K7) (lin3xg2_orbit.compatible_two n K)))|].
 split;[exact (conj (lin3xg2_orbit.two_size n K) (Z.le_refl _))|]. split;[exact (conj Bw Ma)|].
  split;[exact Big|]. split;[exact Ze|]. exact (lin3xy2_kind.deck_two ka 80 80 0).
Qed.

End Kind.
End lin3yb1_kindA.

Module lin3xz0_carry.
(* The line tests the carry conditions directly. A carry must also supply
   the marker at the next deadline, proved in mark_row. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e41_tow lin3e35_kap.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation AP := lin3e9_unit.AP.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Opaque lin3h22_values.amountAt.
Definition carryV (k m i:nat) : bool :=
 let u:=lU k m i in let y:=lP k i u in let P:=lSz k i in
 Nat.ltb u (lM k m i) && Z.leb y (AP P) && Nat.eqb (sl u) 3 &&
 Z.leb (15*lin3e772_index.chargeAt P y) (352*4^Z.of_nat P).
Lemma carryV_row k m i : carryV k m i=true <-> lin3yb1_kind.row_carry k m i /\
 (15*lin3e772_index.chargeAt (lSz k i) (lP k i (lU k m i))<=352*4^Z.of_nat (lSz k i))%Z.
Proof.
 unfold carryV,lin3yb1_kind.row_carry. cbv zeta. rewrite !Bool.andb_true_iff,Nat.ltb_lt,Nat.eqb_eq,!Z.leb_le. tauto.
Qed.
(* What it owes to the row above *)
Local Notation next_mark := lin3yb1_ckind.next_mark.
Local Notation markR := lin3yb1_kindA.markR.
Section Kind.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Hypothesis K : 9<=ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.lU ka m (ka-5)=49.
Hypothesis NT : U 0<m.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Two := lin3xy1_kind.Two n m K Lim Tp NT.
Let Rect := lin3xy1_kind.Rect n m K Lim Tp NT.
Let low := lin3yb1_kind.low n m K Tp.
Let base2 := lin3yb1_kind.base2 n m K Lim.
(* marker 0 of row j+3 at its deadline when row j+2 has slot 3 and a price up to AP *)
Lemma mark_gen j d r W : j<=M -> sl (U j)=3 -> (lP ka j (U j)<=AP (lSz ka j))%Z -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT ka (S j) -> dP d=PL ka (S (S j)) -> lin3e27_geo.vL (lamT (S j)) (kapT ka (S j)) r=W -> (16336*W=lin3w11_mass.massR ka j)%Z ->
 markR (ds j) (bT j) (D (S j)).
Proof.
 intros J Q3 C11 Dv El Ek Ep B Ma. pose proof (low j ltac:(lia)) as L49.
 destruct (lin3yb1_date.split_date (U j) ltac:(lia)) as (Eu & _). rewrite Q3 in Eu.
 destruct (lin3xg2_rows.coords n j) as (El' & Ek' & Ep'). change (D (S j)) with (thirdLength (U j)). rewrite (lin3i27_grow.baseT_low n d2 ds j).
 assert (E4:U j=4*(thirdLength (U j)+3)) by (unfold thirdDate in Eu;lia). set (t:=thirdLength (U j)+3) in *. replace (thirdLength (U j)) with (t-3) by (unfold t;lia).
 refine (next_mark ka j d r W (ds j) (xs j 0) _ t K7 Dv El Ek Ep B Ma (proj1 (Rect j J)) El' Ek' Ep' (lin3xy1_kind.base_row n m K Lim Tp NT j J) (lin3xg2_rows.row_mass n K j) ltac:(lia) _).
 rewrite (lin3yb1_rect.value_is ka j d r (4*t) (2*t) W Dv El Ek B Ma ltac:(lia)),Ep. unfold lin3yb1_date.lP in C11. rewrite E4 in C11. replace (4*t/2) with (2*t) in C11 by (apply (Nat.div_unique (4*t) 2 (2*t) 0);lia).
 change (PL ka (S (S j))) with (lSz ka j). pose proof (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL ka (S (S j)) ltac:(clear - K7;lia))) as Af. change (PL ka (S (S j))) with (lSz ka j) in Af. pose proof (Z.pow_nonneg 4 (Z.of_nat (lSz ka j)) ltac:(clear;lia)). lia.
Qed.
Lemma mark_row j : j<=M -> sl (U j)=3 -> (lP ka j (U j)<=AP (lSz ka j))%Z -> markR (ds j) (bT j) (D (S j)).
Proof.
 intros J Q3 C11. destruct j as [|i].
 - destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). exact (mark_gen 0 d2 amK _ J Q3 C11 (proj1 Two) El Ek Ep base2 (lin3x12_line.line_two ka K7)).
 - destruct (lin3xg2_rows.coords n i) as (El & Ek & Ep).
   exact (mark_gen (S i) (ds i) (xs i 0) _ J Q3 C11 (proj1 (Rect i ltac:(lia))) El Ek Ep (lin3xy1_kind.base_row n m K Lim Tp NT i ltac:(lia)) (lin3xg2_rows.row_mass n K i)).
Qed.
End Kind.
End lin3xz0_carry.

Module lin3yb1_edgeM.
(* The line root with a second visit to row two, expressed over the maps before and after that visit. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation FE := lin3f27_link.FE.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
(* the visit of row two by the root, over maps *)
Local Notation rootLawM := lin3xy2_step.rootLawM.
Local Notation visitedMap := lin3xy2_low.visitedMap.
Notation rootSees N m := (visitedMap (Pnx (upperP (level N))) (lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) (S m))) (only parsing).
Theorem edge_refusalM n m (M M1:list run->list run) : 7<=level n -> lin3yb1_edge1.edgeRootAt n m ->
 (forall Q,Q<lin3x03_mid.cutDate m 3 -> lin3h05_origin.roomAtO true n Q) -> rootSees n m M M1 ->
 forall (FbN:N) X (c:Q*tape),lin3w09_root.callEnd n m FbN (M X) c -> exists dst,c -[tm]->* dst /\ lin3x03_root.atRefusalV n (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m) FbN (M1 X) dst.
Proof.
 intros K At3 Room Vis FbN X c (T1 & post1 & Fr & Y & W2). pose proof At3 as (Lim & Over & Price & Rt & Late).
 destruct (lin3x03_root.root_quietC n m 3 ltac:(clear;lia) ltac:(clear - K;lia) Lim Room FbN T1 post1 c Y Fr) as (c1 & R1 & (Far & O & Fu & _)).
 rewrite (lin3xf3_root.third_row n m) in Far,O,Fu.
 destruct (Vis X) as (w & T2 & Act & End).
 pose proof (lin3xf3_amount.over_amountL (level n) 0 0 0 (S m) ltac:(clear - K;lia) ltac:(apply Lim;unfold lin3x03_mid.cutDate;clear;lia)) as Amt.
 replace (2*S m+4) with (2*m+4+2) in Amt by (clear;lia). replace (2*m+4+2-2) with (2*m+4) in Amt by (clear;lia).
 rewrite <-Amt in Act.
 destruct (lin3yb1_edge1.edge_step n m K Lim Over Price Rt Late FbN T1 post1 c1 _ T2 w Far Fu W2 Act) as (c2 & R2 & F2 & S2).
 assert (O2:lin3e505_clock.ordinary (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m)).
 { pose proof (@lin3h15_e505_clock.next_ordinary true (level n) _ _ O) as N. rewrite (@lin3h17_e512_turn.restart_fields true) in N. exact N. }
 destruct (lin3x08_root.ready_refusal n (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m) ltac:(clear - K;lia) (lin3yb1_edge1.edge_root_ready n m K At3) FbN T2 w c2 (M1 X) ltac:(clear;lia) O2 S2 F2 End) as (dst & R3 & At).
 exists dst. split;[|exact At].
 exact (evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ R2 R3))).
Qed.
Theorem edge_lawM N m (M M1:list run->list run) : let C:=lin3x03_mid.cutDate m 3 in 7<=level N -> lin3yb1_edge5.edgeR N m -> (forall Q,Q<C -> lin3h05_origin.roomAtO true N Q) -> rootSees N m M M1 ->
 rootLawM N m (S C) (2*m+8) (fun X=>lin3e20_zone.trailRuns [lin3yb1_edge2.edgeGap N m] X) (FE,3) M M1.
Proof.
 intros C K7 (Th & X0) Room Vis. pose proof Th as (Lim & Over & Price & Wd & LateC). pose proof Price as (Odd & _ & Cap).
 pose proof (lin3yb1_edge1.edge_root_ready N m K7 Th) as Rd. fold C in Rd,LateC,Lim,Over,Price,Odd,Cap.
 assert (Mk:markerAt 2 C=2*m+8 /\ markerAt 2 (S C)=2*m+8 /\ S C/2=2*m+8).
 { unfold C,lin3x03_mid.cutDate,lin3e259_index.markerAt. split;[|split];symmetry;[apply (Nat.div_unique _ 2 _ 0)|apply (Nat.div_unique _ 2 _ 1)|apply (Nat.div_unique _ 2 _ 0)];clear;lia. }
 destruct Mk as (Mk & Mk1 & Hf).
 assert (EC:2*(2*m+4+2)+3=C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 assert (Sl:lin3e105_skel.rN (lin3yb1_edge2.edgeGap N m)=3 /\ (lin3e93_sweep.p4 (upn N)<=Z.of_N (lin3yb1_edge2.edgeGap N m)<=64*lin3e93_sweep.p4 (Pnx (upn N)))%Z).
 { apply (lin3yb1_edge2.edge_slot N m K7);rewrite EC;[exact Lim|exact X0|exact Wd]. }
 assert (Pb:512<=upn N) by (pose proof (proj1 (lin3e38_lvl.regPL (level N) 1 ltac:(clear - K7;lia))) as B;change (lin3e38_lvl.PL (level N) 1) with (upn N) in B;revert B;generalize (upn N);clear;intros;lia).
 pose proof (lin3yb1_edge2.edge_read (upn N) _ Pb (proj1 Sl) (proj2 Sl)) as Rdg.
 split;[rewrite <-Mk1;exact Rd|]. split;[rewrite Hf;clear;lia|]. split.
 { apply (lin3ya7_roots.tags_first N C (2*m+8) K7);[unfold C,lin3x03_mid.cutDate;clear;lia|]. intros j J. destruct (lin3h70_root.bottom_readyL true (level N) (ltac:(clear - K7;lia))) as [V _]. rewrite Mk in Cap.
   refine (Z.le_trans _ _ _ (lin3e573_order.mark_order (d0 N) (r0 N) C j C (2*m+8) (proj1 V) (proj1 (proj2 (proj2 V))) _ _ (le_n _) _) Cap);unfold C,lin3x03_mid.cutDate;clear - J;lia. }
 split;[|exact (lin3ya7_step.foot_read N (S C) (2*m+8) _ FE 1 ltac:(rewrite Hf;lia)
   ltac:(rewrite Hf;lia) (fun _=>Rdg))].
 intros FbN X c H. destruct (edge_refusalM N m M M1 K7 Th Room Vis FbN X c H) as (dst & Run & At). exists dst. split;[exact Run|]. rewrite <-Mk1. exact At.
Qed.
End lin3yb1_edgeM.

Module lin3yb1_rowsT.
(* Each row acts directly on the tape returned by the upper stack.
   A carry selects the result after one additional walk. *)
Import Individual62 lin3r_rules lin3e41_tow lin3e20_zone lin3e565_seed lin3e570_row lin3e570_ready lin3i36_visit lin3xy2_tape lin3xy2_rows lin3xz1_state
 lin3xv4_state lin3f27_link lin3e221_loop lin3e223_place.
Local Notation deadline := lin3xy0_link.deadline.
Lemma rows_cons P g d r l h W h1 u m cy b st B t ask :
 P=dP d -> (forall x,x<=t -> g x=rowIn d r x) ->
 path d r h1 u m -> lineSlot cy b d r h1 u m st ->
 Nat.min (S u) m<=t<=m -> deadline t ask<=deadline m b ->
 rowsPassM (Pnx (dP d)) (childClock d r) l h W h1 cy B ->
 rowsPassM P g ((d,r,h)::l) (thirdDate h) W t ask (fun X=>atDate d r u (deadline t ask) st (B X)).
Proof.
 intros -> Eg ([L D] & Q & Rg & Pay & Fu) (<- & Pass & More & _) T H Up A R z t0 c V Below (y & Over & St).
 pose proof (visits_ext _ _ _ _ _ (fun x X=>Eg x (Nat.lt_le_incl _ _ X)) V) as V1.
 pose proof (over_visits A d r t h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (Up _ R y t0 c V2 (ex_intro _ z (conj Over Below)) St) as (U & mid & Run & O & Ch).
 destruct (arrive d r h1 u t A U [] mid ltac:(lia) ltac:(lia) Fu V1 O)
   as (w & c1 & Run1 & Start & Rt).
 destruct (Pass t T A U _ w c1 (proj1 V1) (proj2 V1) Ch Start Rt)
   as (dst & Run2 & End).
 eexists _,dst. split;[exact (evstep_trans _ _ _ _ Run (evstep_trans _ _ _ _ Run1 Run2))|].
 split;[exact End|]. rewrite Eg by apply le_n. destruct ask;[|reflexivity].
 exact (More t ltac:(cbn [lin3xy0_link.deadline] in H;lia) _).
Qed.

Definition readsLine b P g n B := forall fr,(b=true -> fr<>FV) ->
 exists out,lin3xv4_link.stackRead P true b n g fr out B.

Lemma read_cons d r h u m cy b st B g n :
 path d r h u m -> lineSlot cy b d r h u m st ->
 readsLine cy (Pnx (dP d)) g n B ->
 readsLine b (dP d) (rowGrow d r u (deadline m b)+g) (S n)
   (fun X=>atDate d r u (deadline m b) st (B X)).
Proof.
 intros (_ & _ & Reg & _) (_ & _ & _ & Read & Exit) Rest fr Nf.
 destruct (Rest (exitAt m b fr st) (fun C=>Exit C fr)) as (out & W).
 pose proof (proj1 (proj1 Reg)) as Big.
 specialize (Read fr Nf). unfold lin3xy0_link.rowRead in Read.
 replace (lin3xy0_link.height d r u m true b) with (rowGrow d r u (deadline m b)) in Read
   by (destruct b;reflexivity).
 exists out. exact (stack_cons (dP d) true b cy n _ _ _ fr _ out _ B ltac:(lia) Read W).
Qed.

(* The last call consumes exactly the extra walk at the first row.
   Both sides of the walk already use the empty list of pending levels. *)
Theorem ends_genM n m l h W B : 7<=level n ->
 (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) ->
 rowsPassM (Pnx (upperP (level n))) (lin3i36_line.callG n) l h W m true B ->
 lin3xy2_mid.endsCallM n m l h W B.
Proof.
 intros K Lim Room Rows FbN R z t c Call St.
 destruct (Rows _ _ _ _ _ (lin3x24_calls.call_visitsV n (4*m+11) K Lim Room FbN m (le_n _)) Call St)
   as (U & mid & Run & (Free & Y) & Carry).
 destruct (lin3x03_calls.root_carryU n ltac:(lia) FbN U _ U (2*m+4) [] [] [] _ mid
   (Room (2*(2*m+4)+3) ltac:(lia)) (Lim (2*(2*m+4)+3) ltac:(lia))
   Y eq_refl eq_refl Carry Free) as (dst & Last & Fr).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Last)|].
 eexists _,[]. exact (conj Fr (conj Y eq_refl)).
Qed.
End lin3yb1_rowsT.

Module lin3yb1_rowsN.
(* Build the visits, width bound and return of the line in the same induction. *)
(* The root may visit the first row once more. In that case its
   return begins at FE and the two tape actions differ by one walk. *)
Import Individual62 lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3b2_rle lin3xy2_tape lin3xy2_step lin3xy2_rows lin3yb1_rowsT
 lin3xz1_state.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation FE := lin3f27_link.FE.
Local Notation deadline := lin3xy0_link.deadline.
Local Opaque lin3h22_values.amountAt.
Definition rowsOn n m CR QE (b:bool) : Prop :=
 let k:=level n in let P:=Pnx (upperP k) in
 let x:=rowIn (lin3e41_fin.d3K k 0 0 0) (@lin3h22_values.amountAt true k 0) (S m) in
 rowsGivenM n m CR QE
   (if b then lin3xy2_low.visitedMap P x else fun B B1=>B1=B)
   (if b then fun f=>f=FE else fun _=>True).

Section Rows.
Variables (n M m h2x q2:nat) (Hf qf:nat->nat) (cy:nat->bool).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Local Notation T := (dP (lin3e584_row.profile (level n) M)).
Definition rowKind j :=
 lineRow (cy (S j)) (cy j) (ds j) (bT j) (Hf j) (dt Hf qf j) (Mj j).
Hypothesis K : 9<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Top : Hf M=10.
Hypothesis Last : cy (S M)=false.
Hypothesis Kd : forall j,j<=M -> rowKind j.

(* In each direction the row uses exactly the same upper suffix.
   Its growth bound telescopes along the stack. *)
Lemma stack a : forall i P g, i+a=S M -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) ->
 exists B gr, rowsPassM P g (lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 ds i a) 10)
   (13*4^a-3) (dP (ds (S M))) (Mj i) (cy i) B /\
   gr+10*(T+7)<=Mj i*(P+7) /\ readsLine (cy i) P gr a B.
Proof.
 induction a as [|a IH];intros i P g Ei -> Eg.
 - rewrite Nat.add_0_r in Ei. subst i. rewrite Last.
   change (Mj (S M)) with (Hf M). rewrite Top,<-(lin3xg2_orbit.row_profile ka M).
   exists (fun X:list run=>X),0. split.
   + intros A R z t c (Fl & _) S0 ->. exists (runsZ (dP (ds (S M))) t R),c.
     split;[constructor|]. split;[exact (Fl _ _ _ _ _ [] S0 eq_refl)|reflexivity].
   + split;[exact (le_n _)|]. intros fr _. exists fr.
     exact (lin3xv4_state.stack_empty _ _ _ _).
 - assert (J:i<=M) by lia. assert (J95:i<=195+ka) by lia.
   destruct (Kd i J) as (Path & st & Slot).
   destruct (IH (S i) _ _ ltac:(lia) (lin3xg2_orbit.size n K i J95)
     (fun x=>lin3xg2_orbit.link n K i x J95)) as (B & gr & Up & Size & Read).
   set (u:=dt Hf qf i) in *. set (m1:=deadline (Mj i) (cy i)).
   exists (fun X:list run=>atDate (ds i) (bT i) u m1 st (B X)),(rowGrow (ds i) (bT i) u m1+gr).
   split.
   + cbn [lin3h53_stack.moved lin3i27_grow.rowsUp]. rewrite lin3i27_grow.rows_cnt.
     pose proof (Nat.pow_nonzero 4 a ltac:(lia)) as Pow.
     replace (3*4^a-3+4^a*10) with (13*4^a-3) by (clear - Pow;lia).
     replace (13*4^(S a)-3) with (thirdDate (13*4^a-3)) by
       (unfold thirdDate;rewrite Nat.pow_succ_r';clear - Pow;lia).
     exact (rows_cons _ g _ _ _ _ _ _ _ _ _ _ _ B (Mj i) (cy i)
       eq_refl (fun x _=>Eg x) Path Slot ltac:(lia) (le_n _) Up).
   + split.
     * pose proof (proj1 Path) as [L U].
       assert (D:u<=m1<=S (Mj i)) by (unfold m1,lin3xy0_link.deadline;destruct (cy i);lia).
       unfold thirdDate in L.
       pose proof (lin3v06_grow.charged (ds i) (bT i) _ _ _ (Hf i) D ltac:(lia)) as Price.
       change (Mj (S i)) with (Hf i) in Size. clear - Size Price. lia.
     * exact (read_cons _ _ _ _ _ _ _ _ _ _ _ Path Slot Read).
Qed.

Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Budget : 4*S m+8<=CR /\ S QE*(up+7)<=18*T.

Lemma root_size u m1 gr : dt2 h2x q2<=u<m -> u<=m1<=S (S m) ->
 gr+10*(T+7)<=h2x*(Pnx (dP d2)+7) ->
 rowGrow d2 amK u m1+gr+
   (rowGrow (lin3e257_measured.lowD ka 3) (@lin3h15_e504_hist.due true ka 0) CR (S QE)+(up+3))<=8*T.
Proof.
 intros [D _] H1 A. destruct Budget as [C B].
 unfold lin3ex6u_y01h_rows.dt2,thirdDate in D.
 pose proof (lin3v06_grow.charged d2 amK _ _ _ h2x H1 ltac:(lia)) as TwoRows.
 pose proof (lin3v06_grow.charged (lin3e257_measured.lowD ka 3) (@lin3h15_e504_hist.due true ka 0)
   CR (S QE) QE _ (conj (Nat.lt_le_incl _ _ Late) (le_n _)) C) as R.
 change (dP (lin3e257_measured.lowD ka 3)) with up in R. rewrite (lin3xg2_orbit.below_two n) in R.
 rewrite Nat.mul_succ_l in B. clear - A B R TwoRows. lia.
Qed.

Theorem rows_givenM b : let u:=dt2 h2x q2 in u<m ->
 lineRow (cy 0) b d2 amK h2x u (S m) -> rowsOn n m CR QE b.
Proof.
 intros u D (Path & st & Slot).
 pose proof (lin3xg2_orbit.below_two n) as E2.
 destruct (stack (S M) 0 (Pnx (dP d2)) (childClock d2 amK) eq_refl
   (eq_sym (proj1 (lin3xg2_orbit.chain_two n K))) (lin3xg2_orbit.link_two n K))
   as (B & gr & Up & Sz & Read).
 set (m1:=deadline (S m) b).
 unfold rowsOn,rowsGivenM.
 exists (fun X:list run=>atDate d2 amK u (S m) st (B X)),
   (fun X:list run=>atDate d2 amK u m1 st (B X)),(rowGrow d2 amK u m1+gr).
 split.
 - unfold lin3xy2_mid.midOrbitM. cbv zeta. replace (ka-6) with M by (clear - EM;lia).
   assert (K7:7<=ka) by lia.
   refine (ends_genM n m _ _ _ _ K7 Lim Room
     (rows_cons _ _ _ _ _ _ _ _ _ _ _ _ _ B m true E2 _ Path Slot ltac:(lia) _ Up)).
   + intros v Hv. exact (lin3xf3_amount.over_amountL ka 80 80 0 v ltac:(lia)
       (Lim (4*S (S v)+2) ltac:(clear - Hv;lia))).
   + unfold lin3xy0_link.deadline. destruct b;lia.
 - split.
   + unfold m1. destruct b;[|reflexivity]. intro X.
     destruct Slot as (_ & _ & More & _).
     pose proof (More (S m) ltac:(cbn [lin3xy0_link.deadline];lia) (B X)) as W.
     rewrite <-E2 in W. do 2 eexists. exact (conj W eq_refl).
   + assert (En:n=S (S M)) by (unfold level in EM;lia).
     split.
     * replace (S (n-3)) with M by lia.
       exact (root_size u m1 gr (conj (le_n _) D)
         ltac:(unfold m1,lin3xy0_link.deadline;destruct b;lia) Sz).
     * intros fr Fr.
       pose proof (read_cons _ _ _ _ _ _ _ _ _ _ _ Path Slot Read) as W.
       rewrite <-En,<-E2 in W.
       destruct (W fr ltac:(intro Hb;subst b;subst fr;discriminate))
         as (out & Runs).
       exists out,b. exact Runs.
Qed.
End Rows.
End lin3yb1_rowsN.

Module lin3yb1_kindN.
(* Specialize the slot request with the actual carry at each level. *)
Import Individual62 lin3e221_loop lin3e223_place lin3e41_tow.
Local Notation lU := lin3yb1_date.lU.
Local Notation markR := lin3yb1_kindA.markR.
Local Notation carryT := lin3yb1_kindA.carryT.
Local Opaque lin3h22_values.amountAt.
Section Kind.
Variables (n m:nat) (cy:nat->bool).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation h2x := (lin3yb1_date.h2 (level n) m).
Local Notation q2 := (lin3yb1_date.s2 (level n) m).
Local Notation Hf := (lin3yb1_date.hf (level n) m).
Local Notation qf := (lin3yb1_date.sf (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Hypothesis K : 9<=ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.lU ka m (ka-5)=49.
Hypothesis NT : U 0<m.
(* The row kinds *)
Hypothesis Law : forall i,i+5<=ka -> lin3yb1_kindA.rowLaw n m (cy i) i.
Hypothesis Cy : forall i,i+5<=ka -> cy i=true -> carryT n m i.
Let two_dt := lin3yb1_kind.two_dt n m K Tp.
Let row_dt := lin3yb1_kind.row_dt n m K Tp.
Let row_mj := lin3yb1_kind.row_mj n m.
Let EMk := lin3yb1_kind.EM n K.
Let facts_row := lin3yb1_kindA.facts_row n m K Lim Tp NT.
Let facts_two := lin3yb1_kindA.facts_two n m K Lim Tp NT.
Theorem kind_rowN j : j<=M -> lin3yb1_rowsN.rowKind n h2x Hf qf cy j.
Proof.
 intro J. unfold lin3yb1_rowsN.rowKind. rewrite (row_dt j J),(row_mj j).
 pose proof (Law (S j) ltac:(lia) _ _ _ (facts_row j J)) as L.
 cbv zeta in L. rewrite <- (lin3i27_grow.baseT_low n d2 ds j) in L.
 exact (L (cy j) (fun C=>proj2 (Cy j ltac:(lia) C))).
Qed.
Variables CR QE : nat.
Hypothesis Late : CR<S QE.
Hypothesis Budget : 4*S m+8<=CR /\
 S QE*(upperP ka+7)<=18*dP (lin3e584_row.profile ka M).
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
(* The root may visit row two again. Take witnesses only as we reach each row. *)
Theorem rows_ofN b : (b=true -> markR d2 amK (S m)) ->
 lin3yb1_rowsN.rowsOn n m CR QE b.
Proof.
 intro Mk.
 assert (Last:cy (S M)=false).
 { destruct (cy (S M)) eqn:H;[|reflexivity].
   destruct (Cy (S M) ltac:(lia) H) as (H1 & _). lia. }
 refine (lin3yb1_rowsN.rows_givenM n M m h2x q2 Hf qf cy K EMk Lim Room
   (lin3yb1_date.top_index ka m K Tp) Last kind_rowN CR QE Late Budget b _ _).
 - rewrite two_dt. exact NT.
 - rewrite two_dt. refine (Law 0 ltac:(lia) _ _ _ facts_two b _).
   intro E. split;[exact (Mk E)|]. intro T. change (U 0=S m) in T. lia.
Qed.
End Kind.
End lin3yb1_kindN.

Module lin3yb1_line.
(* Arithmetic of the line level, k = level N = 1 mod 4, k >= 9. *)
(* The level N as z + 4. *)
Import lin3r_rules lin3e221_loop.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma split_z : exists z,N=S (S (S (S z))) /\ k=S z+7.
Proof. exists (N-4). unfold level in *. lia. Qed.
End Level.
End lin3yb1_line.

Module lin3yb1_stepM.
(* The root and the rows above it share a single growth bound.
   Every incoming front is accepted by the contact at the top. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3ya7_exit lin3ya7_step lin3xy2_sweep.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Theorem sweep_ofE n m z CR h Br f L fr qe g B B1 : level n=z+7 -> 2*(8*level n+64)<=CR -> CR<=L ->
 lin3xy2_step.rootLawM n m CR h Br (f,3) B B1 -> lineExit n L fr qe -> fr<>FV -> winOK n z CR (S L) qe (g+(rowGrow (d0 n) (r0 n) CR (S L)+rootSlack n)) ->
 (exists out b,lin3xv4_link.stackRead (Pnx (upn n)) true b (3+z) g f out B1) ->
 sweepM n m z B.
Proof.
 intros Kz Big Late (RR & Hh & Tags & Way & Foot) (Last & Ex) Nf (Fl & Lw & Hh1 & Hc) (out & b & Lk).
 unfold sweepM. intros FbN zn R c CE.
 cbv zeta in Fl,Lw,Hh1.
 set (gr:=rowGrow (d0 n) (r0 n) CR (S L)+rootSlack n) in *.
 pose proof (lin3w03_size.root_floor (level n) z) as Rf0.
 assert (Lo:Pnx (upn n)+39<=qe) by (revert Fl Rf0;generalize (topT n z) qe (Pnx (upn n));clear;intros;lia).
 assert (Hi:qe+gr+3<=limit (upn n)) by (revert Hc;generalize qe gr g (limit (upn n));clear;intros;lia).
 destruct (guard_any n CR h L ltac:(lia) RR Tags Late Last Big) as (Ok & Gd & Pf).
 assert (Sg:savedAt n CR h (S L)+1<=gr).
 { unfold savedAt,gr,lin3f27_link.rowGrow. replace (S L-CR) with (S (L-CR)) by (clear - Late;lia). cbn [lin3e716_iter.savedCount].
   change (dP (d0 n)) with (upn n). generalize (S (L-CR)*(upn n+3)). intro. clear. lia. }
 destruct (Way FbN (runsZ (dP (lin3e584_row.profile (level n) (S z))) zn R) c CE) as (c1 & Run0 & Ref).
 destruct (Ex CR h _ RR Big Pf ltac:(revert Lo;unfold upperP,Pnx;clear;intros;lia) ltac:(clear - Hi Sg;lia) FbN c1 Ref) as (mid & Run1 & At).
 set (X:=runsZ (dP (lin3e584_row.profile (level n) (S z))) zn R) in *.
 unfold rearAt in At.
 pose proof (lin3i49_form.limit_mono (upn n) (Pnx (upn n)) ltac:(unfold Pnx;clear;lia)) as LM.
 destruct (lin3xv4_link.sweep qe ((S L-CR)*(upn n+3)) gr X Lk At
   ltac:(rewrite (lin3i48_shape.scale_top (level n) z);clear - Fl;lia)
   ltac:(clear - Hc LM;lia)
   (fun s=>Foot (S L) fr qe s ltac:(clear - Late;lia) Nf Ok Gd Lo Hi)) as (dst & q2 & Run & Hi2 & Lo2 & End).
 exists dst,q2,out. split;[exact (evstep_trans _ _ _ _ Run0 (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run1) Run))|].
 split;[|exact End]. revert Lw Hh1 Lo2 Hi2.
 generalize (topT n z) ((S L-CR)*(upn n+3)) g. clear. intros. lia.
Qed.
Definition toRear N :=
 forall src, lin3x32_frame.lineEntry (N-1) (N-4) src ->
 exists dst,src -[tm]->+ dst /\ lin3v11_rear.rear (S N) (N-1) dst.
Theorem step_ofE N z m CR QE h Br f fr qe Ok (Fr:lin3f27_link.front->Prop) :
 N=S (S (S (S z))) -> 9<=level N -> level N mod 4=1 -> 2*(8*level N+64)<=CR -> CR<=QE ->
 (forall B B1,Ok B B1 -> lin3xy2_step.rootLawM N m CR h Br (f,3) B B1) ->
 Fr f -> lineExit N QE fr qe -> fr<>FV ->
 lin3xy2_step.rowsGivenM N m CR QE Ok Fr ->
 (forall g,g<=8*topT N (S z) -> winOK N (S z) CR (S QE) qe g) ->
 toRear N.
Proof.
 intros EN K9 K41 Big Late RL Ff Ex Nf (B & B1 & gr & Orb & HO & Gr & Lk) Window dst0 En.
 replace (N-3) with (S z) in Gr by lia.
 pose proof (Window _ Gr) as Win.
 assert (E3:3+S z=N) by lia.
 replace (N-4) with z in En by lia.
 replace (N-1) with (S (S (S z))) in En |- * by lia.
 pose proof (lin3v19_floor.res_band (S (S (S z)))) as Band.
 rewrite <-EN in Band.
 assert (Ek:level N=S z+7) by (unfold level;lia).
 assert (Odd:Nat.even N=false).
 { apply Bool.not_true_is_false. rewrite Nat.even_spec. intros [u E].
   pose proof (Nat.div_mod_eq (level N) 4). unfold level in *. lia. }
 refine (line_step_sweepM N m (S z) 80 _ B dst0 Ek Odd K9 Band Orb _ ltac:(rewrite EN;exact En)).
 refine (sweep_ofE N m (S z) CR h Br f QE fr qe gr B B1 Ek Big Late (RL B B1 HO) Ex Nf Win _).
 rewrite E3. exact (Lk f Ff).
Qed.
End lin3yb1_stepM.

Module lin3yb1_lineT.
(* A classified stack and either kind of exit lead to a measured rear. *)
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3e35_kap.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation stepFrom := lin3yb1_stepM.toRear.
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Opaque lastTurnL.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation edge3 := lin3yb1_edge5.edge3.
Local Notation rootC := lin3yb1_own.rootC.
Definition rowsGood (N:nat) : Prop :=
 let k:=level N in
 forall QE,lastTurnL k<=QE<=S (lastTurnL k) ->
 forall b,(b=true -> edge3 k) ->
 lin3yb1_rowsN.rowsOn N (rootM k) (rootS k) QE b.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Hypothesis Ro : rowsGood N.
(* Any exit, any root. *)
Theorem behindT z QE fr qe : N=S (S (S (S z))) -> k=S z+7 -> Q<=QE<=S Q -> lin3ya7_exit.lineExit N QE fr qe -> fr<>lin3f27_link.FV ->
 lin3x07_four.qeLift N<=qe<=lin3x07_four.qeLift N+upperP k+10 ->
 stepFrom N.
Proof.
 intros EN Kz Hq Ex Nf Entry. assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range k) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 assert (Lt:rootS k<=QE) by lia. assert (Bs:2*(8*k+64)<=rootS k) by lia.
 assert (Win:forall g,g<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (rootS k) (S QE) qe g).
 { intro g. exact (lin3yb1_own.own_window N _ Kz K9 K41 _ (S QE) qe g Sr ltac:(lia) Entry). }
 destruct (lin3yb1_mroot.root_any N _ Kz K9 K41) as [(h & Br & f & RL)|E3].
 - refine (lin3yb1_stepM.step_ofE N z (rootM k) (rootS k) QE h Br f fr qe _ _ EN K9 K41 Bs Lt _ I Ex Nf (Ro QE Hq false ltac:(discriminate)) Win).
   intros B B1 E. rewrite E. exact (lin3xy2_step.law_map _ _ _ _ _ _ B RL).
 - pose proof (Ro QE Hq true (fun _=>E3)) as R. destruct E3 as (T3 & Np & L3).
   assert (Es:rootS k=S (lin3x03_mid.cutDate (rootM k) 3)) by (unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|];unfold lin3x03_mid.cutDate;(clear - Ec T3;lia)).
   assert (Cv:lin3x03_mid.cutDate (rootM k) 3=rootC k) by (unfold lin3x03_mid.cutDate;(clear - Ec T3;lia)).
   assert (Rt:lin3yb1_edge5.edgeR N (rootM k)) by exact (lin3yb1_edge5.edge_part N (rootM k) K7 ltac:(clear - Ec T3;lia) ltac:(clear - Er;lia) L3).
   assert (RL:forall M M1,lin3xy2_low.visitedMap (lin3e20_zone.Pnx (upperP k)) (lin3e570_row.rowIn (lin3e41_fin.d3K k 0 0 0) (@lin3h22_values.amountAt true k 0) (S (rootM k))) M M1 ->
     lin3xy2_step.rootLawM N (rootM k) (rootS k) (2*rootM k+8) (fun X=>lin3e20_zone.trailRuns [lin3yb1_edge2.edgeGap N (rootM k)] X) (lin3f27_link.FE,3) M M1).
   { intros M M1 V. rewrite Es. exact (lin3yb1_edgeM.edge_lawM N (rootM k) M M1 K7 Rt (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(clear - Cv H;lia)) V). }
   exact (lin3yb1_stepM.step_ofE N z (rootM k) (rootS k) QE _ _ _ fr qe _ _ EN K9 K41 Bs Lt RL eq_refl Ex Nf R Win).
Qed.
Theorem line_ends : lin3xw5_cover.LineGood N -> stepFrom N.
Proof.
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 intros [(fr0 & qe & Pa & Near)|(LP & Fee)].
 - refine (behindT z Q _ _ EN Kz ltac:(lia)
     (lin3ya7_exit.exit_pass N ltac:(lia) fr0 qe Zq Pa) ltac:(destruct fr0;discriminate) _).
   rewrite (lin3yb1_own.short_offset N K9 K41) in Near. clear - Near. lia.
 - exact (behindT z (S Q) _ _ EN Kz ltac:(lia)
     (lin3ya7_exit.exit_late N ltac:(lia) LP Fee) ltac:(destruct (Nat.even _);discriminate) ltac:(lia)).
Qed.
End Level.

Lemma slot_four u : 9<=u -> (lin3yb1_date.sl u=3 <-> u mod 4=0).
Proof.
 intro L. unfold lin3yb1_date.sl. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq (u-9) 4).
 pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound u 4 ltac:(lia)). lia.
Qed.
End lin3yb1_lineT.

Module lin3yb1_lineN.
(* Both ways of entering row two use the same stack through the top. *)
Import lin3r_rules lin3e221_loop lin3e223_place lin3e35_kap.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Section Off.
Variable N : nat.
Local Notation k := (level N).
Theorem offNN (fl:nat->bool) : 9<=k -> k mod 4=1 -> (forall i,fl i=true -> lin3yb1_kind.row_carry k (rootM k) i) ->
 (forall i,i+5<=k -> lin3yb1_kindA.rowLaw N (rootM k) (fl i) i) ->
 lin3yb1_lineT.rowsGood N.
Proof.
 intros K9 K41 FlagG Law. set (m:=rootM k) in *.
 pose proof (lin3xy9_top.last_line k m ltac:(lia) (lin3xy9_top.low_natural k ltac:(lia))) as Tp.
 assert (NT:lU k m 0<m) by (pose proof (lin3xy9_far.two_far k K9) as T;change (lM k (rootM k) 0) with (S m) in T;fold m in T;lia).
 destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Kz). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. fold m in Ec.
 pose proof (lin3yb1_root.start_range k) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er.
 assert (Lim:forall q,q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz K9 K41);lia).
 assert (Cy:forall i,i+5<=k -> fl i=true -> lin3yb1_kindA.carryT N m i).
 { intros i I C. pose proof (FlagG _ C) as (Lt & Cap & Sl). fold m. pose proof (lin3yb1_date.low49 k m K9 Tp i I) as L49.
   pose proof (proj1 (lin3yb1_lineT.slot_four (lU k m i) ltac:(lia)) Sl) as Four.
   assert (I6:S i+5<=k).
   { destruct (Nat.eq_dec i (k-5)) as [E|N0];[exfalso|lia].
     rewrite E,Tp in Four. discriminate. }
   unfold lin3yb1_kindA.carryT. cbv zeta. split;[exact I6|].
   split;[exact (lin3xz0_carry.mark_row N m K9 Lim Tp NT i ltac:(lia) Sl Cap)|].
   intro E. exact (lin3xz5_up.tie_pays k m i ltac:(lia) L49 Four Lt E). }
 intros QE Hq b Edge.
 refine (lin3yb1_kindN.rows_ofN N m fl K9 Lim Tp NT Law Cy
   (rootS k) QE ltac:(lia) (lin3yb1_grow5.root_budget N _ (rootS k) QE Kz K9 Sr Hq)
   (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q ltac:(unfold m in *;lia)) b _).
 intro Hb. destruct (Edge Hb) as (T3 & _ & L3).
 assert (X15:(rootX k<=15*X k)%Z) by
   (pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia));
    unfold lin3e772_index.chargeAt in L3;lia).
 exact (lin3xy1_kind2.four_two N m K9 Lim Tp NT ltac:(lia) X15).
Qed.
End Off.
End lin3yb1_lineN.

Module lin3yb9_near.
(* The line and the ordinary stack share returned slots, replacements and carries. *)
Import Individual62 lin3e221_loop lin3e41_tow lin3e20_zone lin3b2_rle lin3e570_row lin3xy2_rows.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation FV := lin3f27_link.FV.
Local Notation rD := lin3xu0_row.rD.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Hypothesis K : 9<=ka.
Hypothesis I : i+5<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Rdy : lin3xw7_clock.dateOK ka (S i) u.
Let U13 : 13<=u := Nat.le_trans 13 49 _ ltac:(lia) (lin3xw7_clock.date_low _ _ _ Rdy).
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Viab := lin3i37_row.rect_viable d W xs _ _ R.
Let Rg := proj1 (proj2 R).
(* The rectangle funds every date before the cut. Hence the same
   basic row and readiness conditions serve all three cases. *)
Lemma basic : lin3f59_rows.basicRow d r u.
Proof.
 split;[exact Rg|]. split.
 { split;[exact Viab|]. split;[rewrite Ep;apply lin3i43_rows.pl_mod|].
   intro x. rewrite El,Ek. exact (lin3e735_plain.tier_residue ka (S i) ltac:(lia) x). }
 intros a A. apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);
   unfold thirdDate in A;[clear - A;lia|]. apply Nat.Div0.div_le_mono. clear - A. lia.
Qed.
Let Plain := proj1 (proj2 basic).
Let marked := lin3i37_row.marked_age d r u (S i) (proj1 Viab) Co El
  (lin3xw7_clock.age ka (S i) u _ Dh Rdy).
Let ready m := lin3e729_row.ready_marked d r (S i) u m Viab El Ra Li marked.
Let fund := proj2 (proj2 basic).
Let clear_at x := lin3xw7_clock.clear_after d r ka (S i) u x ltac:(lia) ltac:(lia) Ep El Ek Plain Rdy.
Let last D := lin3i43_root.pos_wide d r (D-1).

(* An ordinary slot includes a tie. In that case there are no
   turns unless the row below asks for one, and the toll is needed
   only if that turn is taken. *)
Lemma ordinary D b : u<=D -> (u<D -> (dM d<y)%Z) ->
 (u<lin3xy0_link.deadline D b -> (tollL P<=y)%Z) ->
 (valueAt d r (D-1) 0<=AP P)%Z -> (b=true -> lin3yb1_kindA.markR d r D) ->
 lineSlot false b d r h u D (lin3xz1_state.retained d r u).
Proof.
 intros U Stop Paid Ze Mk.
 assert (Old:forall a,a<u -> (rowPrice d r a<=dM d)%Z).
 { intros a A. exact (proj2 (lin3e570_block.price_bounds _ _ _ (fund a A))). }
 assert (Upper:D<=lin3xy0_link.deadline D b) by (destruct b;cbn [lin3xy0_link.deadline];lia).
 split;[reflexivity|]. split.
 - intros t Bound A R0 T z c F Wk Ch. change (R0=T) in Ch. subst T.
   refine (lin3xu8_pass.pass_row d r (S i) u t A c z R0 F Wk ltac:(lia)
     _ (ready _) _).
   + split;[lia|]. split;[|exact Old].
     destruct (Nat.eq_dec u t) as [E|E];[left;exact E|right;apply Stop;lia].
   + destruct (le_lt_dec t u) as [L|L];[left;exact L|right;apply Paid;lia].
 - split.
   + intros t Bound T. exact (lin3e771_retry.paid_pass d r (S i) u t T
       (ready _) Old ltac:(lia) (Paid ltac:(lia))).
   + split;[|discriminate]. intros fr Nf.
     apply (lin3xt0_krow.read_returned d r (S i) u D true b fr basic ltac:(lia) U).
     intro Turn. split;[exact (ready _)|]. split;[exact (clear_at u (le_n _))|].
     split;[exact (Paid Turn)|].
     destruct b.
     * destruct (Mk eq_refl) as [Saved|Spent].
       -- left. cbn [lin3xy0_link.deadline]. replace (S D-1) with D by lia.
          exact (lin3f68_mark.marker_pos d r D ltac:(apply Nat.div_str_pos;lia) Saved).
       -- right. exact (conj eq_refl (conj (Nf eq_refl) Spent)).
     * left. exact (last D ltac:(lia) Ze).
Qed.

Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis Q : q<=3.
Hypothesis money : (dM d<y)%Z.
Lemma wind : lin3xu2_seed.windowed P (dh d) y.
Proof.
 pose proof (marked u (u/2) (le_n _) (le_n _)) as A. change (valueAt d r u (u/2)) with y in A. rewrite Fh,Fc in A.
 pose proof (lin3xw4_res.row_windowed ka i y (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear - I;lia) A) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear - I;lia)),<-Ep in H. exact H.
Qed.
Lemma scales : 2<=dh d /\ 3*dh d+4<=P.
Proof. pose proof (lin3xw4_row.row_scale ka i (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear - I;lia)) as H. rewrite <-Fh,(lin3xu0_row.row_size ka i (PeanoNat.Nat.lt_le_incl _ _ K7) ltac:(clear - I;lia)),<-Ep in H. exact H. Qed.
Theorem line_base : lin3zg_deck.deckBase d r u (S i).
Proof.
 constructor;[exact Rg|exact Plain| |exact (ready _)|exact U13|exact money|exact fund|
   exact (clear_at _ (Nat.le_succ_diag_r u))|exact scales|exact wind].
 rewrite Ek. exact (lin3e305_room.kap_all ka (S i) ltac:(lia)).
Qed.
Theorem line_free : lin3zg_free.freeRow d r u (S i) (lin3xz3_adic.floorR ka i).
Proof.
 refine (lin3zg_free.free_at ka i d r u (PeanoNat.Nat.lt_le_incl _ _ K7) I El Ek Ep line_base _ Rdy).
 unfold lin3xz3_adic.floorR. pose proof Dh as A. clear - A. lia.
Qed.
Hypothesis Tl : (y<tollL P)%Z.
(* ---- the carrying row: date 0 mod 4, 15 A <= 352 X; one visit of the row above *)
Section Carry.
Hypothesis M4 : u mod 4=0.
Hypothesis Ch : (15*chargeAt P y<=352*X)%Z.
Local Notation g := (lin3e570_slots.feeAt d r (thirdDate h)).
Lemma q3 : q=3. Proof. pose proof M4 as M. pose proof Q as Q0. unfold thirdDate in M. clear - M Q0. pose proof (Nat.div_mod_eq (9+4*h+q) 4). lia. Qed.
Lemma h_is : lin3e565_tail.thirdLength u=h.
Proof. rewrite q3. exact (lin3i09_fee.third_len h 3 ltac:(lia)). Qed.
Lemma earlier_blocks : forall j,j<=h -> lin3e583_block.routePaid d r j.
Proof.
 intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W xs _ _ R j);[clear - Hj;lia|].
 rewrite q3. replace (8+4*h+3) with (1+(5+2*h)*2) by (clear;lia).
 rewrite Nat.div_add by discriminate. clear - Hj. change (1/2) with 0. lia.
Qed.
Lemma last_window : lin3e583_link.priceAccepts d r (thirdDate h) y.
Proof.
 apply (lin3ex6u_c_h50_bridge.rect_window d W xs _ _ R).
 symmetry. apply (Nat.mod_unique _ _ (4+2*h));unfold thirdDate;clear;lia.
Qed.
Definition carrySlot : list run->list run := lin3e20_zone.trailRuns [lin3e768_pass.backGap P y g].
Lemma carry_pass t : u<t -> through d r h u (lin3xz1_state.Row (S u) carrySlot FE F1 true) t.
Proof.
 intros L A R0 T z c F Wk Child Start Out.
 exact (lin3xy4_gate.send_visit d r (S i) h u t A R0 T z c line_base
   ltac:(rewrite q3;reflexivity) L Tl Ch earlier_blocks last_window F Wk Child Start Out).
Qed.
End Carry.

(* The same replacement works for every turn from the day after the
   cut. Whether the next row was visited affects only the initial tape. *)
Lemma replacement cy D b S0 f f1 :
 u<D -> (valueAt d r (D-1) 0<=AP P)%Z -> (b=true -> lin3yb1_kindA.markR d r D) ->
 lin3zg_deck.nearReads P S0 f f1 -> (cy=true -> f<>FV /\ f1<>FV) ->
 (forall t,u<t -> through d r h u (lin3xz1_state.Row (S u) S0 f f1 cy) t) ->
 lineSlot cy b d r h u D (lin3xz1_state.Row (S u) S0 f f1 cy).
Proof.
 intros L Ze Mark Rd Exit Pass.
 split;[reflexivity|]. split;[intros t H;apply Pass;lia|]. split.
 - intros t H T. exact (lin3zg_deck.slot_raise _ _ _ _ line_base Tl t (S0 T) ltac:(lia)).
 - split.
   + intros fr Nf. exact (lin3zg_deck.slot_read _ _ _ _ line_base Tl S0 f f1 D true b fr Rd L
       (last D ltac:(lia) Ze) (fun E=>conj (Mark E) (Nf E))).
   + intros C fr. destruct (Exit C) as (H & H1).
     change (lin3xy0_link.next (S u=?D) f f1 b fr<>FV). destruct (S u=?D),b,fr;assumption.
Qed.

Theorem line_kind cy D b : (cy=true <-> lin3zg_free.carries d r u) ->
 u<D -> (valueAt d r (D-1) 0<=AP P)%Z -> (b=true -> lin3yb1_kindA.markR d r D) ->
 exists st,lineSlot cy b d r h u D st.
Proof.
 intros Flag L Ze Mark. destruct cy.
 - pose proof (proj1 Flag eq_refl) as Cr. pose proof Cr as (_ & M4 & Ch).
   pose proof (lin3zg_free.carry_read _ _ _ _ line_base Tl Cr) as Rd. rewrite (h_is M4) in Rd.
   exists (lin3xz1_state.Row (S u) carrySlot FE F1 true).
   exact (replacement true D b _ _ _ L Ze Mark Rd ltac:(intros;split;discriminate) (carry_pass M4 Ch)).
 - destruct (lin3zg_free.free_slot _ _ _ _ _ line_free Tl) as [(S0 & f & f1 & Vs & Rd)|Cr];
   [|discriminate (proj2 Flag Cr)].
   exists (lin3xz1_state.Row (S u) S0 f f1 false).
   refine (replacement false D b _ _ _ L Ze Mark Rd ltac:(discriminate) _).
   intros t H A R0 T z c F Wk Ch. change (R0=T) in Ch. subst T.
   exact (Vs t A R0 z c H F Wk).
Qed.
End One.
End lin3yb9_near.

Module lin3yb7_step.
(* Keep the original slot in a tie or after payment. In every other case replace it at the next date. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e41_tow.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation carryV := lin3xz0_carry.carryV.
Local Notation rowLaw := lin3yb1_kindA.rowLaw.
Theorem law_all n i : let k:=level n in let m:=rootM k in
 9<=k -> i+5<=k -> rowLaw n m (carryV k m i) i.
Proof.
 intros k m K I d W xs F. cbv zeta. intros b Ask.
 unfold lin3yb1_kindA.rowFacts in F. cbv zeta in F. fold k in F,Ask|-*.
 unfold lin3yb1_kindA.extra in Ask. cbv zeta in Ask.
 set (u:=lU k m i) in *. set (D:=lM k m i) in *.
 destruct F as ((El & Ek & Ep) & R & (Ra & Li & Co) & (Dh & Mc) & (Bw & Ma) & Big & Ze & Fh & Fc).
 assert (Pr:lin3e570_row.rowPrice d (xs 0) u=lP k i u).
 { exact (lin3yb1_rect.value_is k i d (xs 0) u (u/2) W (proj1 R) El Ek Bw Ma
     ltac:(apply Nat.Div0.div_le_upper_bound;lia)). }
 assert (Sz:dP d=lSz k i) by exact Ep.
 pose proof (lin3xw7_clock.date_low _ _ _ Big) as U49.
 destruct (lin3yb1_date.split_date u ltac:(lia)) as (Eu & Q).
 destruct (lin3yb1_date.date_line k m i) as (Bound & Stop & _). fold u D in Bound,Stop.
 assert (Mo:u<D -> (dM d<lin3e570_row.rowPrice d (xs 0%nat) u)%Z).
 { intro L. rewrite Pr. destruct Stop as [E|E];[lia|exact (Z.le_lt_trans _ _ _ Mc E)]. }
 pose proof (lin3xz0_carry.carryV_row k m i) as Flag.
 unfold lin3yb1_kind.row_carry in Flag. fold u D in Flag.
 rewrite (lin3yb1_lineT.slot_four u ltac:(lia)) in Flag.
 assert (Cases:u<D /\ (lP k i u<tollL (lSz k i))%Z \/
   u=D \/ (tollL (lSz k i)<=lP k i u)%Z) by lia.
 set (h:=lin3e565_tail.thirdLength u) in *. set (q:=sl u) in *.
 clearbody h q u. subst u.
 split;[exact (lin3xy1_one.path_rect d W xs h q D R Q Bound)|].
 destruct Cases as [(L & Un)|Normal].
 - rewrite <-Pr,<-Sz in Un.
   refine (lin3yb9_near.line_kind n i d W xs h q K I El Ek Ep R Ra Li Co Dh Big Fh Fc Q
     (Mo L) Un _ D b _ L Ze (fun E=>proj1 (Ask E))).
   unfold lin3zg_free.carries. rewrite Pr,Sz,Flag. tauto.
 - assert (C:carryV k m i=false).
   { destruct (carryV k m i);[|reflexivity]. destruct (proj1 Flag eq_refl) as ((L & Cap & _) & _).
     pose proof (lin3xy9_far.ap_toll k i ltac:(lia)). lia. }
   rewrite C. eexists. refine (lin3yb9_near.ordinary n i d W xs h q K I El Ek Ep R Ra Li Co Dh
     Big D b Bound Mo _ Ze (fun E=>proj1 (Ask E))).
   intro Turn. rewrite Pr,Sz. destruct Normal as [E|Paid];[|exact Paid].
   destruct b;[exact (proj2 (Ask eq_refl) E)|cbn [lin3xy0_link.deadline] in Turn;lia].
Qed.

Theorem offS N : let k:=level N in 9<=k -> k mod 4=1 -> lin3yb1_lineT.rowsGood N.
Proof.
 intros k K9 K41. apply (lin3yb1_lineN.offNN N (carryV k (rootM k)) K9 K41).
 - intros i C. exact (proj1 (proj1 (lin3xz0_carry.carryV_row k _ i) C)).
 - intros i I. exact (law_all N i K9 I).
Qed.
Theorem to_rear N : 9<=level N -> level N mod 4=1 -> lin3yb1_stepM.toRear N.
Proof.
 intros K M. exact (lin3yb1_lineT.line_ends N K M (offS N K M) (lin3ya5_stops.line_stop N K M)).
Qed.

(* The older line statement follows by composing with any preceding run. *)
Theorem line_step k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k.
Proof.
 intros K M. assert (E:level (k-4)=k) by (unfold level;lia).
 pose proof (to_rear (k-4) ltac:(rewrite E;exact K) ltac:(rewrite E;exact M)) as H.
 unfold lin3yb1_stepM.toRear in H. unfold lin3ex1_levels.stepAt. rewrite M. intros c d Start Run En.
 replace (k-4-1) with (k-5) in H by lia. replace (k-4-4) with (k-8) in H by lia.
 destruct (H d En) as (mid & R1 & At).
 destruct (lin3v11_rear.enter _ _ _ At) as (dst & R2 & Ent).
 pose proof (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ R1 R2)) as R.
 exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|].
 unfold lin3ex1_levels.entry. replace (S k-4) with (S (k-4)) by lia.
 replace (S k-6) with (k-5) by lia. exact Ent.
Qed.
End lin3yb7_step.
