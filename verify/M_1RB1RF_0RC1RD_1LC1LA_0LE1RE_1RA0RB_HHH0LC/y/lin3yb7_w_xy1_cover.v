(* lin3yb7_w_xy1_cover (stage lin3xy1), written by work/lin3xy1/gen.py: THE LINE'S ROWS COVER AND THE LINE LEVEL WITHOUT GAP_corner: line_rows_cover3, line_bumped_cover3, line_level3. No level by itself, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3yb7_ready.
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
From L3 Require lin3yb1_line2.
Local Notation growO := lin3yb1_line2.growO.
(* ROWS *)
From L3 Require lin3yb7_w_xy1_kind lin3yb7_w_xy1_kind2 lin3yb7_w_xy1_orbit lin3yb1_line2.
Local Notation rootGap2 := lin3yb1_line2.rootGap2.
(* THE ROW GAPS WITHOUT THE CORNER: lin3yb1_cover.LROWGAP, lin3yb1_line.ownGap, rowsGapL less GAP_corner *)
Definition LROWGAP3 (n m CR QE:nat) : Prop := let k:=level n in
 GAP_miss k m \/ GAP_edge k m \/ GAP_spent_high k m \/ GAP_carry_line k m \/ GAP_spent_mid k m \/ GAP_two_tie k m \/ GAP_grow k m CR QE \/ ROWGAP_date k m.
Definition ownGap3 (k:nat) : Prop := let m:=rootM k in
 GAP_miss k m \/ GAP_edge k m \/ GAP_spent_high k m \/ GAP_carry_line k m \/ GAP_spent_mid k m \/ GAP_two_tie k m \/ ROWGAP_date k m.
Definition rowsGapL3 (k:nat) : Prop := (lin3ya3_z_xs4_line.LinePass (k-4) \/ lin3xw5_cover.lateStop (k-4) \/ lin3ya7_rest.goneStop (k-4)) /\ ownGap3 k.
(* INCLUSIONS: the old lists are the new ones and the corner *)
Lemma row_split n m CR QE : LROWGAP n m CR QE <-> LROWGAP3 n m CR QE \/ GAP_corner (level n) m. Proof. unfold LROWGAP,LROWGAP3. cbv zeta. tauto. Qed.
Lemma own_split k : lin3yb1_line.ownGap k <-> ownGap3 k \/ GAP_corner k (rootM k). Proof. unfold lin3yb1_line.ownGap,ownGap3. cbv zeta. tauto. Qed.
Lemma rows_in k : rowsGapL3 k -> lin3yb1_line.rowsGapL k. Proof. intros (A & B). split;[exact A|]. apply own_split. left. exact B. Qed.
Theorem own_gap3 n z CR QE : level n=z+7 -> 9<=level n -> lin3yb1_own.rootC (level n)<=CR<=S (lin3yb1_own.rootC (level n)) -> lastTurnL (level n)<=QE<=S (lastTurnL (level n)) ->
 LROWGAP3 n (rootM (level n)) CR QE -> ownGap3 (level n).
Proof.
 intros Kz K9 Hc Hq G. unfold ownGap3. cbv zeta. unfold LROWGAP3 in G. cbv zeta in G.
 assert (T:{lin3yb1_date.topDatesL (level n) (rootM (level n))}+{~lin3yb1_date.topDatesL (level n) (rootM (level n))}) by (unfold lin3yb1_date.topDatesL;lin3yb1_cover.dec).
 destruct T as [T|T];[|unfold ROWGAP_date;tauto]. pose proof (lin3yb1_grow.grow_own n z CR QE Kz K9 T Hc Hq). tauto.
Qed.
Theorem line_rows_cover3 n m CR QE : 9<=level n -> lin3ex6_open.openReady (level n) -> (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) -> CR<S QE -> lin3ya7_rest.rowsGiven n m CR QE \/ LROWGAP3 n m CR QE.
Proof.
 intros K9 Lf Lim Room Late. set (k:=level n). unfold LROWGAP3. cbv zeta. fold k.
 destruct (lt_dec (lin3yb1_date.lU k m 0) m) as [NT|T];[|right;do 5 right;left;unfold GAP_two_tie;lia].
 assert (Dd:{lin3yb1_date.topDatesL k m}+{~lin3yb1_date.topDatesL k m}) by (unfold lin3yb1_date.topDatesL;dec).
 destruct Dd as [Tp|Tp];[|right;do 7 right;right;exact Tp].
 assert (Ld:{lin3yb1_date.GAP_low_cut k m}+{~lin3yb1_date.GAP_low_cut k m}) by (unfold lin3yb1_date.GAP_low_cut;dec).
 destruct Ld as [L|NL];[right;do 7 right;left;exact L|].
 assert (Gd:{GAP_grow k m CR QE}+{~GAP_grow k m CR QE}) by (unfold GAP_grow,growthZ;dec).
 destruct Gd as [G|NG];[right;do 6 right;left;exact G|].
 assert (Gz:growthZ (Z.of_nat (P0K k)) (k-6) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (lin3ex6u_y01h_rows.dt2 (lin3yb1_date.h2 k m) (lin3yb1_date.s2 k m)))
  (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j))).
 { unfold GAP_grow,growthZ in NG. unfold growthZ. lia. }
 destruct (lin3yb1_date.cut_index k m K9 Tp NL) as (c & CM & Sz & Ti).
 destruct (lin3yb7_w_xy1_kind.rows_or n m c (conj K9 (le_n _)) Lf Lim Tp NT CM Sz Ti Room CR QE Late Gz) as [R|(i & I & G)];[left;exact R|right].
 destruct G as [G|[G|[G|[G|G]]]].
 - left. exists i. split;assumption.
 - right;left. exists i. split;assumption.
 - do 3 right;left. exists i. split;assumption.
 - do 2 right;left. exists i. split;assumption.
 - do 4 right;left. exists i. split;assumption.
Qed.
Theorem bumped_or n m c : 9<=level n<=level n -> lin3ex6_open.openReady (level n) -> (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 lin3yb1_date.topDatesL (level n) m -> lin3yb1_date.lU (level n) m 0<m -> c<level n-6 ->
 lin3ex6u_y01h_orbit.rowSizes (level n) (lin3yb1_date.h2 (level n) m) (lin3yb1_date.s2 (level n) m) c (lin3yb1_date.hf (level n) m) (lin3yb1_date.sf (level n) m) ->
 lin3ex6u_y01h_orbit.rowTies (level n-6) c (lin3yb1_date.hf (level n) m) (lin3yb1_date.sf (level n) m) -> (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) ->
 forall CR QE,CR<S QE -> growthZ (Z.of_nat (P0K (level n))) (level n-6) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (lin3ex6u_y01h_rows.dt2 (lin3yb1_date.h2 (level n) m) (lin3yb1_date.s2 (level n) m)))
  (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf (level n) m) (lin3yb1_date.sf (level n) m) j)) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 (level n) m) (lin3yb1_date.hf (level n) m) j)) ->
 growO (level n) m CR QE -> lin3yb1_own.rootC (level n)=4*m+15 -> (rootX (level n)<=15*X (level n))%Z ->
 (rowsBumpedG n m CR QE \/ row_tall (level n) m) \/ exists i,i+5<=level n /\ lin3yb1_kind.rowGap (level n) m i.
Proof.
 intros K Lf Lim Tp NT CM Sz Ti Room CR QE Late Gz Go2 EC X15.
 destruct (lin3yb7_w_xy1_kind.kind_two n m c K Lim Tp NT CM Sz) as [K2|G];[|right;exists 0;split;[lia|exact G]].
 destruct (lin3yb7_w_xy1_kind2.again_two n m c K Lim Tp NT CM Sz EC X15) as [[(Go & Ag)|T]|G];[|left;right;exact T|right;exists 0;split;[lia|exact G]].
 destruct (lin3yb7_w_xy1_kind.kinds_all n m c K Lf Lim Tp NT CM Sz Ti (S (level n-6)) (le_n _)) as [Kd|(j & J & G)];[left;left|right;exists (S j);split;[lia|exact G]].
 exact (lin3yb7_w_xy1_orbit.rows_bumped n (level n-6) m _ _ c _ _ _ _ _ _ K ltac:(lia) Lf Lim Room (lin3yb1_kind.Ch n m c K Tp NT CM) (lin3yb7_ready.slots_of _ _ _ _ _ _ Sz) Ti (lin3yb7_w_xy1_kind.Rect n m c K Lf Lim Tp NT CM) (lin3yb7_w_xy1_kind.Two n m c K Lim Tp NT CM)
  _ _ Sz K2 (fun j J=>Kd j ltac:(lia)) CR QE Late Gz Go Ag Go2 (lin3yb1_kind.front_top n m c K Tp NT CM)).
Qed.
Theorem line_bumped_cover3 n m CR QE : 9<=level n -> lin3ex6_open.openReady (level n) -> (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level n) Q) ->
 (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q) -> CR<S QE ->
 (lin3yb1_date.topDatesL (level n) m -> growO (level n) m CR QE) -> lin3yb1_own.rootC (level n)=4*m+15 -> (lin3yb1_root.rootX (level n)<=15*4^Z.of_nat (upperP (level n)))%Z ->
 (rowsBumpedG n m CR QE \/ row_tall (level n) m) \/ LROWGAP3 n m CR QE.
Proof.
 intros K9 Lf Lim Room Late Gr2 EC X15. set (k:=level n). unfold LROWGAP3. cbv zeta. fold k.
 destruct (lt_dec (lin3yb1_date.lU k m 0) m) as [NT|T];[|right;do 5 right;left;unfold GAP_two_tie;lia].
 assert (Dd:{lin3yb1_date.topDatesL k m}+{~lin3yb1_date.topDatesL k m}) by (unfold lin3yb1_date.topDatesL;dec).
 destruct Dd as [Tp|Tp];[|right;do 7 right;right;exact Tp].
 assert (Ld:{lin3yb1_date.GAP_low_cut k m}+{~lin3yb1_date.GAP_low_cut k m}) by (unfold lin3yb1_date.GAP_low_cut;dec).
 destruct Ld as [L|NL];[right;do 7 right;left;exact L|].
 assert (Gd:{GAP_grow k m CR QE}+{~GAP_grow k m CR QE}) by (unfold GAP_grow,growthZ;dec).
 destruct Gd as [G|NG];[right;do 6 right;left;exact G|].
 assert (Gz:growthZ (Z.of_nat (P0K k)) (k-6) (Z.of_nat CR) (Z.of_nat QE) (Z.of_nat m) (Z.of_nat (lin3ex6u_y01h_rows.dt2 (lin3yb1_date.h2 k m) (lin3yb1_date.s2 k m)))
  (fun j=>Z.of_nat (lin3ex6u_y01h_rows.dt (lin3yb1_date.hf k m) (lin3yb1_date.sf k m) j)) (fun j=>Z.of_nat (lin3ex6u_y01h_rows.Mf (lin3yb1_date.h2 k m) (lin3yb1_date.hf k m) j))).
 { unfold GAP_grow,growthZ in NG. unfold growthZ. lia. }
 destruct (lin3yb1_date.cut_index k m K9 Tp NL) as (c & CM & Sz & Ti).
 destruct (bumped_or n m c (conj K9 (le_n _)) Lf Lim Tp NT CM Sz Ti Room CR QE Late Gz (Gr2 Tp) EC X15) as [R|(i & I & G)];[left;exact R|right].
 destruct G as [G|[G|[G|[G|G]]]].
 - left. exists i. split;assumption.
 - right;left. exists i. split;assumption.
 - do 3 right;left. exists i. split;assumption.
 - do 2 right;left. exists i. split;assumption.
 - do 4 right;left. exists i. split;assumption.
Qed.
Section Level.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma split_z : exists z,N=S (S (S (S z))) /\ 1<=z /\ k=S z+7.
Proof. exists (N-4). unfold level in *. lia. Qed.
Theorem three_ends : (lin3ya3_z_xs4_line.LinePass N -> stepFrom N \/ rootGap k \/ ownGap3 k) /\
 (lin3xw5_cover.lateStop N -> stepFrom N \/ rootGap k \/ ownGap3 k) /\
 (lin3ya7_rest.goneStop N -> stepFrom N \/ rootGap k \/ ownGap3 k).
Proof.
 destruct split_z as (z & EN & Z1 & Kz). assert (K7:7<=k) by lia.
 pose proof (lin3yb1_root.start_range N _ Kz K9 K41) as Sr. pose proof (lin3yb1_own.own_early N _ Kz K9) as Er. pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec.
 pose proof (lin3yb1_own.own_open N K9) as Lf.
 assert (Lt:rootS k<Q) by lia. assert (Big:2*(8*k+64)<=rootS k) by lia.
 assert (Lim:forall q,q<=4*rootM k+11 -> @lin3h17_e546_gate.rootLimit true k q) by (intros q H;apply (lin3yb1_own.own_limit N _ Kz);lia).
 assert (Room:forall q,q<=4*rootM k+11 -> lin3h05_origin.roomAtO true N q) by (intros q H;apply (lin3yb1_own.own_room N _ Kz K9 K41);lia).
 pose proof (lin3xw5_facts.kept_at_last k K9) as Zq. unfold lin3xw5_facts.mark0 in Zq.
 pose proof (lin3yb1_own.own_full N _ Kz K9 K41 _ Sr) as Sf. pose proof (lin3yb1_own.own_lift N _ Kz K9 K41 _ Sr) as Sl.
 split;[|split].
 - intros (fr0 & qe & Pa & Near).
   destruct (lin3yb1_root.root_cover N _ Kz K9 K41 Q ltac:(lia) Zq) as [(h & Br & f & RL)|G];[|right;left;exact G].
   destruct (line_rows_cover3 N (rootM k) (rootS k) Q K9 Lf Lim Room ltac:(lia)) as [R|G];[left|right;right;exact (own_gap3 N _ _ Q Kz K9 Sr ltac:(lia) G)].
   refine (lin3yb1_line.step_of N z _ _ Q Q h Br f (lin3x03_tape.settle fr0) qe EN Z1 K9 K41 Lf Big ltac:(lia) Zq RL (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) R _).
   intros ws G. exact (lin3ya7_step.win_pass N (S z) _ qe ws Kz Sf Near G).
 - intros (LP & V).
   destruct (lin3yb1_root.root_cover N _ Kz K9 K41 (S Q) ltac:(lia) V) as [(h & Br & f & RL)|G];[|right;left;exact G].
   destruct (line_rows_cover3 N (rootM k) (rootS k) (S Q) K9 Lf Lim Room ltac:(lia)) as [R|G];[left|right;right;exact (own_gap3 N _ _ (S Q) Kz K9 Sr ltac:(lia) G)].
   refine (lin3yb1_line.step_of N z _ _ (S Q) (S Q) h Br f _ _ EN Z1 K9 K41 Lf Big ltac:(lia) V RL (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) R _).
   intros ws G. exact (lin3ya7_step.win_late N (S z) _ ws Kz Sl G).
 - intros (LP & Toll & Fee).
   destruct (lin3yb1_root.root_cover N _ Kz K9 K41 Q ltac:(lia) Zq) as [(h & Br & f & RL)|G];[|right;left;exact G].
   destruct (line_rows_cover3 N (rootM k) (rootS k) Q K9 Lf Lim Room ltac:(lia)) as [R|G];[left|right;right;exact (own_gap3 N _ _ Q Kz K9 Sr ltac:(lia) G)].
   refine (lin3yb1_line.step_of N z _ _ Q Q h Br f _ _ EN Z1 K9 K41 Lf Big ltac:(lia) Zq RL (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) R _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Level.
Section Low.
Variable N : nat.
Local Notation k := (level N).
Local Notation Q := (lastTurnL (level N)).
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Hypothesis Lo3 : lin3yb1_line2.low3 k.
Theorem low_ends : (lin3ya3_z_xs4_line.LinePass N -> stepFrom N \/ row_tall k (rootM k) \/ ownGap3 k) /\
 (lin3xw5_cover.lateStop N -> stepFrom N \/ row_tall k (rootM k) \/ ownGap3 k) /\
 (lin3ya7_rest.goneStop N -> stepFrom N \/ row_tall k (rootM k) \/ ownGap3 k).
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
 assert (Rows:forall QE,Q<=QE<=S Q -> rowsBumpedG N (rootM k) (rootS k) QE \/ row_tall k (rootM k) \/ ownGap3 k).
 { intros QE Hq. destruct (line_bumped_cover3 N (rootM k) (rootS k) QE K9 Lf Lim Room ltac:(lia) (fun Tp=>lin3yb1_grow2.grow_ownO N _ (rootS k) QE Kz K9 Tp Sr Hq) EC X15) as [[R|T]|G];
    [left;exact R|right;left;exact T|right;right;exact (own_gap3 N _ _ QE Kz K9 Sr Hq G)]. }
 rewrite Es in Lt,Sf,Sl,Rows.
 split;[|split].
 - intros (fr0 & qe & Pa & Near). destruct (Rows Q ltac:(lia)) as [R|G];[left|right;exact G].
   refine (lin3yb1_line2.step_low N z (rootM k) Q Q (lin3x03_tape.settle fr0) qe EN Z1 K9 K41 Lf HD Big ltac:(lia) Zq Lo RoomC (lin3ya7_exit.exit_pass N K7 fr0 qe Pa) ltac:(destruct fr0;discriminate) R _).
   intros ws G. exact (lin3ya7_step.win_pass N (S z) _ qe ws Kz Sf Near G).
 - intros (LP & V). destruct (Rows (S Q) ltac:(lia)) as [R|G];[left|right;exact G].
   refine (lin3yb1_line2.step_low N z (rootM k) (S Q) (S Q) _ _ EN Z1 K9 K41 Lf HD Big ltac:(lia) V Lo RoomC (lin3ya7_exit.exit_late N K7 LP) ltac:(destruct (Nat.even _);discriminate) R _).
   intros ws G. exact (lin3ya7_step.win_late N (S z) _ ws Kz Sl G).
 - intros (LP & Toll & Fee). destruct (Rows Q ltac:(lia)) as [R|G];[left|right;exact G].
   refine (lin3yb1_line2.step_low N z (rootM k) Q Q _ _ EN Z1 K9 K41 Lf HD Big ltac:(lia) Zq Lo RoomC (lin3ya7_exit.exit_gone N K7 LP Toll Fee) ltac:(discriminate) R _).
   intros ws G. exact (lin3ya7_rest.win_gone N (S z) _ _ Kz Lt Sl (Nat.le_trans _ _ _ G (Nat.le_add_r _ _))).
Qed.
End Low.
Theorem line_rests3 k : 9<=k -> k mod 4=1 -> lin3xw5_use.lineRests (fun j=>rootGap2 j \/ rowsGapL3 j) k.
Proof.
 intros K9 K41. pose proof (lin3yb1_line.level_four k K9) as E. pose proof (three_ends (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41)) as (P & Lt & G). rewrite E in P,Lt,G.
 destruct (Nat.eq_dec (rootT k) 3) as [T3|T3];[destruct (lin3yb1_root.pays_dec k) as [Py|Np];[|destruct (Z_le_dec (2*rootX k) (11*X k)) as [L|L]]|].
 all:unfold lin3xw5_use.lineRests;cbv zeta in *;unfold rowsGapL3.
 3:{ assert (In:rootGap k -> rootGap2 k).
   { unfold lin3yb1_root.rootGap,rootGap2. intros [A|[A|[A|[A|A]]]];try tauto. do 4 right. left. destruct A as (A & B & D). exact (conj A (conj B (conj D (proj1 (Z.nle_gt _ _) L)))). }
   split;[|split];intro H;[pose proof (P H)|pose proof (Lt H)|pose proof (G H)];tauto. }
 1,3:assert (In:rootGap k -> rootGap2 k) by (unfold lin3yb1_root.rootGap,rootGap2;intros [A|[A|[A|[A|A]]]];try tauto;destruct A as (A & B & _);contradiction);
  (split;[|split];intro H;[pose proof (P H)|pose proof (Lt H)|pose proof (G H)];tauto).
 clear P Lt G. assert (Lo:lin3yb1_line2.low3 k) by exact (conj T3 (conj Np L)).
 pose proof (low_ends (k-4) ltac:(rewrite E;exact K9) ltac:(rewrite E;exact K41) ltac:(rewrite E;exact Lo)) as (P & Lt & G). rewrite E in P,Lt,G.
 assert (In:row_tall k (rootM k) -> rootGap2 k) by (intro T;unfold rootGap2;do 5 right;exact (conj Lo T)).
 split;[|split];intro H;[pose proof (P H)|pose proof (Lt H)|pose proof (G H)];tauto.
Qed.
(* THE LINE LEVEL: lin3yb1_line2.line_level2 with GAP_corner gone; no hypothesis *)
Theorem line_level3 k : 9<=k -> k mod 4=1 -> lin3ex1_levels.stepAt k \/ lin3ya1_rung.lineGap6 k \/ rootGap2 k \/ rowsGapL3 k.
Proof. intros K9 K41. exact (lin3ya1_rung.line_off_gaps6 _ k K9 K41 (line_rests3 k K9 K41)). Qed.
