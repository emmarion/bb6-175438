(* lin3yb1_line2 (stage lin3yb1, by hand): THE LINE LEVEL WITH THE LOW ROOT OF REMAINDER 3 STEPPED.  k = level N = 1 mod 4, k >= 9, m = rootM k, X = 4^upperP k, x = rootX k.
   low3 k       : C = 3 mod 4, the root does not pay, 2 x <= 11 X.  low_ends: then the level steps at each of the three endings, or ownGap k, or row_tall k m.
   rootGap2 k   : lin3yb1_root.rootGap with ROOT_occ_three replaced by two parts of it:
     ROOT_three_high  C = 3 mod 4, no pay, 11 X < 2 x, x <= AP;
     ROOT_three_tall  low3 k and row two of the line is paid, over AP at marker 0 at S m, with fewer than two markers to spare at its date (lin3yb1_kind2.row_tall).
   gap2_in      : rootGap2 k -> rootGap k.
   line_level2  : stepAt k, or lineGap6 k, or rootGap2 k, or rowsGapL k (the row gaps are those of lin3yb1_line, unchanged).
   No level by itself, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit lin3e584_row lin3ex6_open lin3h17_e546_gate lin3h05_origin lin3e227_upper lin3e573_order lin3e257_measured lin3h15_e504_hist lin3h92_meter lin3f27_link lin3f27_fold lin3x03_tape lin3x03_mid lin3x32_frame lin3x07_site lin3x10_leanroot lin3x31_empty lin3h68_root lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_rest lin3xg2_level lin3xw5_facts lin3xw5_cover lin3xw5_use lin3ya1_rung lin3ex1_levels lin3yb1_grow lin3yb1_own lin3yb1_root lin3yb1_cover.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place lin3ex6u_base.
From L3 Require lin3yb1_line lin3yb1_kind lin3yb1_kind2 lin3yb1_rows2 lin3yb1_step2 lin3yb1_low lin3yb1_grow2 lin3yb1_date lin3xf3_ofree lin3ya3_rows lin3ya7_third.
From L3 Require Import lin3e35_kap lin3ex6u_y01h_free lin3yb1_cover.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation rootGap := lin3yb1_root.rootGap.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation rowsGiven := lin3ya7_rest.rowsGiven.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Opaque lin3h68_root.rootDateL lastTurnL.
Local Notation ownGap := lin3yb1_line.ownGap.
Local Notation rowsGapL := lin3yb1_line.rowsGapL.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootPays := lin3yb1_root.rootPays.
Local Notation rowsBumpedG := lin3yb1_rows2.rowsBumpedG.
Local Notation row_tall := lin3yb1_kind2.row_tall.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Definition growO (k m CR QE:nat) : Prop := lin3xf3_ofree.growthO (Z.of_nat (P0K k)) (k-6) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (lin3ex6u_y01h_rows.dt2 (lin3yb1_date.h2 k m) (lin3yb1_date.s2 k m)))
 (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j)).
(* ROWS *)
Theorem bumped_or n m c : 9<=level n<=level n -> lin3ex6_open.openReady (level n) -> (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 lin3yb1_date.topDatesL (level n) m -> lin3yb1_date.lU (level n) m 0<m -> (forall i,i+5<=level n -> ~lin3yb1_kind.row_corner (level n) m i) -> c<level n-6 ->
 lin3ex6u_y01h_orbit.rowSizes (level n) (lin3yb1_date.h2 (level n) m) (lin3yb1_date.s2 (level n) m) c (lin3yb1_date.hf (level n) m) (lin3yb1_date.sf (level n) m) ->
 lin3ex6u_y01h_orbit.rowTies (level n-6) c (lin3yb1_date.hf (level n) m) (lin3yb1_date.sf (level n) m) -> (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) ->
 forall CR QE,CR<S QE -> growthZ (Z.of_nat (P0K (level n))) (level n-6) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (lin3ex6u_y01h_rows.dt2 (lin3yb1_date.h2 (level n) m) (lin3yb1_date.s2 (level n) m)))
  (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf (level n) m) (lin3yb1_date.sf (level n) m) j)) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 (level n) m) (lin3yb1_date.hf (level n) m) j)) ->
 growO (level n) m CR QE -> lin3yb1_own.rootC (level n)=4*m+15 -> (rootX (level n)<=15*X (level n))%Z ->
 (rowsBumpedG n m CR QE \/ row_tall (level n) m) \/ exists i,i+5<=level n /\ lin3yb1_kind.rowGap (level n) m i.
Proof.
 intros K Lf Lim Tp NT NCo CM Sz Ti Room CR QE Late Gz Go2 EC X15.
 destruct (lin3yb1_kind.kind_two n m c K Lim Tp NT NCo CM Sz) as [K2|G];[|right;exists 0;split;[lia|exact G]].
 destruct (lin3yb1_kind2.again_two n m c K Lim Tp NT NCo CM Sz EC X15) as [[(Go & Ag)|T]|G];[|left;right;exact T|right;exists 0;split;[lia|exact G]].
 destruct (lin3yb1_kind.kinds_all n m c K Lf Lim Tp NT NCo CM Sz Ti (S (level n-6)) (le_n _)) as [Kd|(j & J & G)];[left;left|right;exists (S j);split;[lia|exact G]].
 exact (lin3yb1_rows2.rows_bumped n (level n-6) m _ _ c _ _ _ _ _ _ K ltac:(lia) Lf Lim Room (lin3yb1_kind.Ch n m c K Tp NT CM) Sz Ti (lin3yb1_kind.Rect n m c K Lf Lim Tp NT NCo CM) (lin3yb1_kind.Two n m c K Lim Tp NT NCo CM)
  _ _ K2 (fun j J=>Kd j ltac:(lia)) Go Ag CR QE Late Gz Go2 (lin3yb1_kind.front_top n m c K Tp NT CM)).
Qed.
Theorem line_bumped_cover n m CR QE : 9<=level n -> lin3ex6_open.openReady (level n) -> (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) -> CR<S QE ->
 (lin3yb1_date.topDatesL (level n) m -> growO (level n) m CR QE) -> lin3yb1_own.rootC (level n)=4*m+15 -> (lin3yb1_root.rootX (level n)<=15*4^Z.of_nat (upperP (level n)))%Z ->
 (rowsBumpedG n m CR QE \/ row_tall (level n) m) \/ LROWGAP n m CR QE.
Proof.
 intros K9 Lf Lim Room Late Gr2 EC X15. set (k:=level n). unfold LROWGAP. cbv zeta. fold k.
 destruct (lt_dec (lin3yb1_date.lU k m 0) m) as [NT|T];[|right;do 6 right;left;unfold GAP_two_tie;lia].
 assert (Dd:{lin3yb1_date.topDatesL k m}+{~lin3yb1_date.topDatesL k m}) by (unfold lin3yb1_date.topDatesL;dec).
 destruct Dd as [Tp|Tp];[|right;do 8 right;right;exact Tp].
 assert (Ld:{lin3yb1_date.GAP_low_cut k m}+{~lin3yb1_date.GAP_low_cut k m}) by (unfold lin3yb1_date.GAP_low_cut;dec).
 destruct Ld as [L|NL];[right;do 8 right;left;exact L|].
 assert (Cd:{GAP_corner k m}+{~GAP_corner k m}) by (unfold GAP_corner,lin3yb1_kind.row_corner;dec).
 destruct Cd as [Co|NCo];[right;do 5 right;left;exact Co|].
 assert (Gd:{GAP_grow k m CR QE}+{~GAP_grow k m CR QE}) by (unfold GAP_grow,growthZ;dec).
 destruct Gd as [G|NG];[right;do 7 right;left;exact G|].
 assert (Gz:growthZ (Z.of_nat (P0K k)) (k-6) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (lin3ex6u_y01h_rows.dt2 (lin3yb1_date.h2 k m) (lin3yb1_date.s2 k m)))
  (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j))).
 { unfold GAP_grow,growthZ in NG. unfold growthZ. lia. }
 destruct (lin3yb1_date.cut_index k m K9 Tp NL) as (c & CM & Sz & Ti).
 assert (NC:forall i,i+5<=k -> ~lin3yb1_kind.row_corner k m i) by (intros i I C;apply NCo;exists i;split;assumption).
 destruct (bumped_or n m c (conj K9 (le_n _)) Lf Lim Tp NT NC CM Sz Ti Room CR QE Late Gz (Gr2 Tp) EC X15) as [R|(i & I & G)];[left;exact R|right].
 destruct G as [G|[G|[G|[G|G]]]].
 - left. exists i. split;assumption.
 - right;left. exists i. split;assumption.
 - do 3 right;left. exists i. split;assumption.
 - do 2 right;left. exists i. split;assumption.
 - do 4 right;left. exists i. split;assumption.
Qed.
(* ROOT GAPS *)
Definition low3 (k:nat) : Prop := rootT k=3 /\ ~rootPays k /\ (2*rootX k<=11*X k)%Z.
Definition ROOT_three_high (k:nat) : Prop := rootT k=3 /\ ~rootPays k /\ (rootX k<=lin3e9_unit.AP (upperP k))%Z /\ (11*X k<2*rootX k)%Z.
Definition ROOT_three_tall (k:nat) : Prop := low3 k /\ row_tall k (rootM k).
Definition rootGap2 (k:nat) : Prop := lin3yb1_root.ROOT_extra k \/ lin3yb1_root.ROOT_miss_odd k \/ lin3yb1_root.ROOT_miss_even k \/ lin3yb1_root.ROOT_occ_one k \/ ROOT_three_high k \/ ROOT_three_tall k.
Lemma low_cap k : 7<=k -> (2*rootX k<=11*X k)%Z -> (rootX k<=lin3e9_unit.AP (upperP k))%Z.
Proof.
 intros K H. pose proof (lin3h78_wide.ap_form _ (lin3e38_lvl.regPL k 1 ltac:(lia))) as Ap. change (lin3e38_lvl.PL k 1) with (upperP k) in Ap. rewrite Ap. pose proof (lin3yb1_low.small_size k K). lia.
Qed.
(* INCLUSION: the new list lies in the old one *)
Theorem gap2_in k : 7<=k -> rootGap2 k -> rootGap k.
Proof.
 intros K G. unfold rootGap2,lin3yb1_root.rootGap in *. destruct G as [G|[G|[G|[G|[G|G]]]]];try tauto;do 4 right.
 - destruct G as (A & B & D & _). exact (conj A (conj B D)).
 - destruct G as ((A & B & D) & _). exact (conj A (conj B (low_cap k K D))).
Qed.
(* THE STEP *)
Theorem step_low N z m QE QE' fr qe : N=S (S (S (S z))) -> 1<=z -> 9<=level N -> level N mod 4=1 -> lin3ex6_open.openReady (level N) -> level N<=16*m+43 -> let C:=lin3x03_mid.cutDate m 3 in 2*(8*level N+64)<=C -> S C<=QE ->
 (lin3e573_order.valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP (level N)))%Z -> lin3ya7_third.lowThird N m -> (forall Q,Q<C -> lin3h05_origin.roomAtO true N Q) -> lin3ya7_exit.lineExit N (S QE) fr qe -> fr<>lin3f27_link.FV ->
 rowsBumpedG N m (S C) QE' -> (forall ws,rowsGrow ws+rowGrow (d0 N) (r0 N) (S C) (S QE')<=8*topT N (S z) -> lin3ya7_step.winOK N (S z) (S C) (S QE) qe (rowsGrow ws+rowGrow (d0 N) (r0 N) (S C) (S QE))) ->
 stepFrom N.
Proof.
 intros EN Z1 K9 K41 Lf HD C Big Late Zero Lo Room Ex Nf (lc & lt & qs & hc & P & g & ws & all & Orb & Ag & Sh & Len & Gr & Lk) Win src dst0 Start Run En. subst N.
 change (lin3x32_frame.lineEntry (S (S (S z))) (z-0) dst0) in En. rewrite Nat.sub_0_r in En.
 exact (lin3yb1_step2.third_restG z m QE fr qe all lc lt qs hc P g ws src dst0 Z1 K9 K41 Lf HD Big Late Zero Lo Room Ex Nf Orb Ag Sh Len (Win _ Gr) Lk Start Run En).
Qed.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Hypothesis Lo3 : low3 k.
Theorem low_ends : (lin3ya3_z_xs4_line.LinePass N -> stepFrom N \/ row_tall k (rootM k) \/ ownGap k) /\
 (lin3xw5_cover.lateStop N -> stepFrom N \/ row_tall k (rootM k) \/ ownGap k) /\
 (lin3ya7_rest.goneStop N -> stepFrom N \/ row_tall k (rootM k) \/ ownGap k).
Proof.
 destruct Lo3 as (T3 & Np & L3). destruct (lin3yb1_line.split_z N K9 K41) as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 pose proof (lin3yb1_own.own_open N K9) as Lf. pose proof (lin3yb1_own.own_depth N _ Kz K9) as HD.
 assert (Es:rootS k=S (lin3x03_mid.cutDate (rootM k) 3)) by (unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|];unfold lin3x03_mid.cutDate;lia).
 assert (EC:lin3yb1_own.rootC k=4*rootM k+15) by lia.
 assert (Lt:rootS k<Q) by lia. assert (Big:2*(8*k+64)<=lin3x03_mid.cutDate (rootM k) 3) by lia.
 assert (Lim:forall q,q<=4*rootM k+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz);lia).
 assert (Room:forall q,q<=4*rootM k+11 -> lin3h05_origin.roomAtO true N q) by (intros q H;apply (lin3yb1_own.own_room N _ Kz K9 K41);lia).
 assert (RoomC:forall q,q<lin3x03_mid.cutDate (rootM k) 3 -> lin3h05_origin.roomAtO true N q) by (intros q H;apply (lin3yb1_own.own_room N _ Kz K9 K41);lia).
 pose proof (lin3yb1_low.low_own N (rootM k) K7 EC ltac:(lia) L3) as Lo.
 pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 pose proof (lin3yb1_own.own_full N _ Kz K9 K41 _ Sr) as Sf. pose proof (lin3yb1_own.own_lift N _ Kz K9 K41 _ Sr) as Sl.
 assert (X15:(rootX k<=15*X k)%Z) by (pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia));lia).
 assert (Rows:forall QE,Q<=QE<=S Q -> rowsBumpedG N (rootM k) (rootS k) QE \/ row_tall k (rootM k) \/ ownGap k).
 { intros QE Hq. destruct (line_bumped_cover N (rootM k) (rootS k) QE K9 Lf Lim Room ltac:(lia) (fun Tp=>lin3yb1_grow2.grow_ownO N _ (rootS k) QE Kz K9 Tp Sr Hq) EC X15) as [[R|T]|G];
    [left;exact R|right;left;exact T|right;right;exact (lin3yb1_line.own_gap N _ _ QE Kz K9 Sr Hq G)]. }
 rewrite Es in Lt,Sf,Sl,Rows.
 split;[|split].
 - intros (fr0 & qe & Pa & Near). destruct (Rows Q ltac:(lia)) as [R|G];[left|right;exact G].
   refine (step_low N z (rootM k) Q Q (lin3x03_tape.settle fr0) qe EN Z1 K9 K41 Lf HD Big ltac:(lia) Zq Lo RoomC (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) R _).
   intros ws G. exact (lin3ya7_step.win_pass N (S z) _ qe ws Kz Sf Near G).
 - intros (LP & V). destruct (Rows (S Q) ltac:(lia)) as [R|G];[left|right;exact G].
   refine (step_low N z (rootM k) (S Q) (S Q) _ _ EN Z1 K9 K41 Lf HD Big ltac:(lia) V Lo RoomC (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) R _).
   intros ws G. exact (lin3ya7_step.win_late N (S z) _ ws Kz Sl G).
 - intros (LP & Toll & Fee). destruct (Rows Q ltac:(lia)) as [R|G];[left|right;exact G].
   refine (step_low N z (rootM k) Q Q _ _ EN Z1 K9 K41 Lf HD Big ltac:(lia) Zq Lo RoomC (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) R _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Level.
Theorem line_rests2 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>rootGap2 j \/ rowsGapL j) k.
Proof.
 intros K9 K41. destruct (Nat.eq_dec (rootT k) 3) as [T3|T3];[destruct (lin3yb1_root.pays_dec k) as [Py|Np];[|destruct (Z_le_dec (2*rootX k) (11*X k)) as [L|L]]|].
 all:pose proof (lin3yb1_line.line_rests k K9 K41) as (P & Lt & G);unfold lin3xw5_use.lineRests;cbv zeta in *.
 3:{ (* over 11/2 X *)
   assert (In:rootGap k \/ rowsGapL k -> rootGap2 k \/ rowsGapL k).
   { unfold lin3yb1_root.rootGap,rootGap2. intros [[A|[A|[A|[A|A]]]]|A];try tauto. left. do 4 right. left. destruct A as (A & B & D). exact (conj A (conj B (conj D (proj1 (Z.nle_gt _ _) L)))). }
   split;[|split];intro H;[pose proof (P H)|pose proof (Lt H)|pose proof (G H)];tauto. }
 1,3:assert (In:rootGap k \/ rowsGapL k -> rootGap2 k \/ rowsGapL k) by (unfold lin3yb1_root.rootGap,rootGap2;intros [[A|[A|[A|[A|A]]]]|A];try tauto;destruct A as (A & B & _);contradiction);
  (split;[|split];intro H;[pose proof (P H)|pose proof (Lt H)|pose proof (G H)];tauto).
 clear P Lt G. pose proof (lin3yb1_line.level_four k K9) as E. assert (Lo:low3 k) by exact (conj T3 (conj Np L)).
 pose proof (low_ends (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) ltac:(rewrite E;exact Lo)) as (P & Lt & G). rewrite E in P,Lt,G.
 assert (In:row_tall k (rootM k) -> rootGap2 k) by (intro T;unfold rootGap2;do 5 right;exact (conj Lo T)). unfold lin3yb1_line.rowsGapL.
 split;[|split];intro H;[pose proof (P H)|pose proof (Lt H)|pose proof (G H)];tauto.
Qed.
Theorem line_level2 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ lin3ya1_rung.lineGap6 k \/ rootGap2 k \/ rowsGapL k.
Proof. intros K9 K41. exact (lin3ya1_rung.line_off_gaps6 _ k K9 K41 (line_rests2 k K9 K41)). Qed.
