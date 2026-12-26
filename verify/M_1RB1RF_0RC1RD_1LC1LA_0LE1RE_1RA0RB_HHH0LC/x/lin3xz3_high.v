(* lin3xz3_high, by hand (stage lin3xz3): THE CHILD ON THE ROWS PRICED BETWEEN AP AND THE TOLL, date + 1 < deadline: lin3xz3_zero.ChildF in three bands.
   slot_zeroF : the lean rear read at head digit 0 with a floor f (the text of lin3ya4_lean0.lean_slot; marks from lin3xz4_read, trains from lin3xz3_train), 8.67 X <= price <= toll - 8 L_f.
   child_band : an even date, price under 8.67 X (lin3xz3_band.band_child);   child_odd : an odd date, price up to 10.66 X (lin3ya4_lean0.lean_slot, date lin3xy7_ap.ap_date);   child_high : 8.67 X .. toll, either date.
   child_law  : every such row has a law lin3xx7_law.LawF with ChildF, front F1 at dates 3 mod 4.
   No level cap, no width, no test. *)
From L3 Require lin3xv6_link lin3xy0_link lin3xz3_zero lin3xz3_inst lin3xz3_band lin3xz3_adic lin3xz3_train lin3xz4_read lin3xz4_row lin3xz4_law lin3xz4_num lin3xy7_ap lin3ya4_lean0 lin3ya4_miss1 lin3xv4_link lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_link lin3ya8_z_xv4_read lin3xt2_walk lin3xt2_read lin3xy0_row lin3xy4_law lin3xx3_fit lin3xx7_law lin3f79_base lin3xs6_z_f27_link lin3f27_link lin3xu0_row lin3x11_debris lin3xe3_num.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e105_skel lin3e714_train lin3e93_sweep lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3e227_upper lin3e525_tick lin3xu0_state lin3xv6_kind.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker tollL lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Local Notation AP := lin3e9_unit.AP.
Local Notation frontL := lin3xv4_read.frontL.
Local Notation zeroRead := lin3xz3_zero.zeroRead.
Section Slot.
Variables (P f K:nat) (x:Z) (G:N).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg0 : lin3e38_sz.RegSz P.
Hypothesis Big : 976<=P.
Hypothesis Hi : (867*4^Z.of_nat P<=100*x)%Z.
Hypothesis HiF : (x+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Hypothesis Gg : (p4 (P-10)<=Z.of_N G-4*(tollL P-x)-12<=64*p4 (Pnx P))%Z.
Theorem slot_zeroF mg a b : rOK mg -> rOK (mg+1) -> lin3ya8_z_xv4_read.slotRead P G a b -> zeroRead P (frontL b) (fun T=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)) mg.
Proof.
 intros R0 R1 W q s Q Lim H.
 destruct (lin3xz4_read.tail_ok P f K x G Fo Rg0 Big Hi HiF KP Dk) as (Fl & Ll & Lr).
 pose proof (lin3xz4_read.rest_low P f K x G Fo Big KP Gg) as Rf. pose proof (lin3xz4_read.rest_res P f K x G Big KP Gg) as Rr.
 set (g:=Z.to_N (Z.of_N G-4*(tollL P-x)-12)) in *.
 assert (F2:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.Div0.mul_div_le P 2);lia).
 assert (Hh:(p4 f<=p4 P)%Z) by (apply lin3x11_debris.p4_mono;lia).
 destruct (lin3xz3_train.first_train 0 P f ltac:(lia) Fo K _ _ g mg q s Fl ltac:(intro b0;cbn [lin3exi_bottom.endRes];apply Lr) ltac:(lia) ltac:(cbn [length];rewrite Ll;lia) Rf R0 R1 Q ltac:(lia) (or_introl H)) as (o & l & e & Run & Mg & D).
 cbn [length] in Mg. rewrite Ll,Rr in Mg. replace (q+(S (P-K+1)+K+3)) with (q+P+5) in Mg by lia.
 assert (Sh:forall T,trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G K a b T)=trailRuns (sixGap P::lin3xt2_read.tailGs P K x) (runsA K (Some g) (runsA P a (runsB P b T)))) by reflexivity.
 destruct a as [y|];cbn [lin3ya8_z_xv4_read.slotRead] in W.
 - destruct W as (Rg & Yr & Wb). rewrite Rg in Mg.
   destruct (lin3xz3_train.next_train 0 P f ltac:(lia) Fo P y (mg+1) (q+P+5) e ltac:(lia) ltac:(unfold lin3xx3_fit.fitF;lia) R1 ltac:(lia) ltac:(lia) Mg) as (o2 & l2 & e2 & Run2 & M2 & D2).
   destruct (lin3ya4_lean0.word_zero P K G Big KP mg b (rN y) (q+P+5+P+2) e2 R1 Wb ltac:(lia) ltac:(lia) M2) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D,D2,D3. reflexivity.
 - destruct (lin3ya4_lean0.word_zero P K G Big KP mg b (rN G) (q+P+5) e R1 W ltac:(lia) ltac:(lia) Mg) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3).
   do 2 eexists. exists e3,y3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run3)|]. split;[exact M3|]. split;[lia|].
   intro T. rewrite Sh,D. cbn [runsA]. rewrite D3. reflexivity.
Qed.
End Slot.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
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
Hypothesis Last : 0<wideMarker d r (m-1).
Hypothesis Lo : (AP P<y)%Z.
Hypothesis Hi : (y<tollL P)%Z.
Local Notation leanS := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r u)).
Lemma ready h : lin3e729_row.readyRow d r (S j) u h. Proof. intros _. exact (lin3xu0_row.row_ready k j K J ltac:(lia)). Qed.
Lemma floor49 : 49<=u. Proof. exact (lin3xy4_law.floor_of k j K J5). Qed.
Lemma digits : lin3e716_turn.digitOK d r m. Proof. exact (lin3xy0_row.digits_at k j K J ltac:(lia) Lo). Qed.
Theorem child_band : u mod 2=0 -> (100*y<867*X)%Z -> lin3xz3_zero.ChildF k j (lin3xz3_band.bandSlot (lin3xz3_adic.floorR k j) d r u) (lin3xz3_band.bandFront P y u).
Proof.
 intros Ev Hb. pose proof floor49 as U. pose proof (lin3xz3_inst.band_row k j K J5 Jm Ev Lo Hb) as H.
 apply (lin3xz3_zero.child_from k j K J);[lia|exact Jm|exact Last| |exact digits|].
 - intros h Lh L1. exact (lin3xz3_zero.guards_row d r u h (S j) (ready h) ltac:(lia) ltac:(lia) Lo (lin3xz3_inst.band_marks k j K J5 Jm Ev Lo Hb h ltac:(lia) L1)).
 - intros mg R0 R1. destruct (lin3xz3_band.band_child d r u (S j) (lin3xz3_adic.floorR k j) H mg R0 R1) as (gr & Gr & A). exact (lin3xz3_zero.zero_slot0 _ _ _ _ _ Gr A).
Qed.
Theorem child_odd : u mod 2=1 -> (100*y<=1066*X)%Z -> lin3xz3_zero.ChildF k j leanS (lin3xv4_link.leanFront u).
Proof.
 intros Od Hb. pose proof floor49 as U. pose proof (fun h Lh L1=>lin3xy7_ap.ap_date k j h K J ltac:(lia) Jm Od Lo Hb Lh L1) as H.
 apply (lin3xz3_zero.child_from k j K J);[lia|exact Jm|exact Last| |exact digits|].
 - intros h Lh L1. exact (lin3ya4_lean0.lean_guards d r u h (S j) (H h Lh L1)).
 - intros mg R0 R1 w s Q Lim St. pose proof (H m (le_n _) Last) as H0. pose proof (proj1 (proj1 (lin3xu0_row.row_reg k j K J))) as Big.
   pose proof (lin3ya8_z_xv4_link.slot_ok d r u m (S j) H0) as Sl. destruct (lin3ya8_z_xv4_link.drop_nums d r u m (S j) H0) as (N3 & N4).
   unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r u) as [[[j0 G] sa] sb]. destruct Sl as (Gg & Rs & Ff).
   destruct (lin3ya4_lean0.lean_slot P _ y G Big (lin3ya8_z_xv4_link.low_band d r u m (S j) H0) Hb N3 N4 Gg mg sa sb w s R0 R1 Rs Q ltac:(lia) St) as (o & l & e & y1 & Run & M & Wy & D).
   exists o,l,e,y1. split;[exact Run|]. split;[rewrite <-Ff;exact M|]. split;[lia|exact D].
Qed.
Theorem child_high : (867*X<=100*y)%Z -> lin3xz3_zero.ChildF k j leanS (lin3xv4_link.leanFront u).
Proof.
 intros Hb. pose proof floor49 as U. pose proof (fun h Lh L1=>lin3xz4_law.high_date k j h K J5 Jm Lh L1 Hb Hi) as H.
 apply (lin3xz3_zero.child_from k j K J);[lia|exact Jm|exact Last| |exact digits|].
 - intros h Lh L1. exact (lin3xz3_zero.guards_row d r u h (S j) (ready h) ltac:(lia) ltac:(lia) Lo (lin3xz4_row.layers _ _ _ _ _ _ (H h Lh L1))).
 - intros mg R0 R1. pose proof (H m (le_n _) Last) as H0. pose proof H0 as (R & _ & _ & _ & _ & _ & _ & A & B & Fo & _). pose proof (proj1 R) as Rs.
   pose proof (lin3xz4_row.slot_ok _ _ _ _ _ _ H0) as Sl. destruct (lin3xz4_row.drop_nums _ _ _ _ _ _ H0) as (N3 & N4).
   unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r u) as [[[j0 G] sa] sb]. destruct Sl as (Gg & Rd & Ff). rewrite <-Ff.
   exact (slot_zeroF P (lin3xz4_num.fr k j) _ y G Fo Rs (proj1 Rs) A B N3 N4 Gg mg sa sb R0 R1 Rd).
Qed.
(* lin3xy4_law.law_lean with its slot named: the visit, the walk to a raised deadline (alive or gone) *)
Theorem lean_law : u mod 2=1 -> (100*y<=1066*X)%Z -> lin3xx7_law.LawF k j leanS (lin3xv4_link.leanFront u).
Proof.
 intros Od Hb. pose proof floor49 as U. pose proof (fun h Lh L1=>lin3xy7_ap.ap_date k j h K J ltac:(lia) Jm Od Lo Hb Lh L1) as Date.
 pose proof (Date m (le_n _) Last) as H. pose proof (lin3xv4_link.band _ _ _ _ _ H) as Bd. destruct (lin3xv6_link.rok j) as (R0 & R1).
 split;[exact Jm|]. split;[lia|]. split;[exact Hi|]. split.
 - intros A R z c Fl Wk St Rt. pose proof H as (_ & _ & _ & Rdy & _ & _ & Q & _).
   exact (lin3xv4_visit.lean_visit A d r (S j) u m R z c Fl Wk ltac:(lia) Rdy Q Bd (lin3xv4_link.even_over _ _ _ _ _ H) ltac:(lia) St Rt).
 - intros b fr lo hi Rs Q1 Q2. destruct b;[|exact (lin3ya8_z_xv4_link.lean_walk d r u m (S j) H _ fr lo hi R0 R1 Q1 Q2)].
   destruct (Rs eq_refl) as ([Zr|Gn] & Nf).
   + assert (L1:0<wideMarker d r (S m-1)) by (replace (S m-1) with m by lia;exact (saved_pos k j m K J ltac:(lia) Zr)).
     exact (lin3ya8_z_xv4_link.lean_walk d r u (S m) (S j) (Date (S m) ltac:(lia) L1) _ fr lo hi R0 R1 Q1 Q2).
   + exact (lin3xy0_link.lean_gone d r u m (S j) H Gn (lin3xy0_row.two_before k j K J ltac:(lia) Gn) digits _ fr lo hi R0 R1 Nf Q1 Q2).
Qed.
Lemma lean_three : u mod 4=3 -> lin3xv4_link.leanFront u=lin3f27_link.F1.
Proof. intro M. unfold lin3xv4_link.leanFront. rewrite M. reflexivity. Qed.
Theorem child_law : exists Sl f,lin3xx7_law.LawF k j Sl f /\ (u mod 4=3 -> f=lin3f27_link.F1) /\ lin3xz3_zero.ChildF k j Sl f.
Proof.
 assert (Rw:lin3xy4_law.rowDate k j m) by exact (conj Jm (conj (le_n _) Last)).
 destruct (Z_le_gt_dec (867*X) (100*y)) as [Hb|Hb].
 - do 2 eexists. split;[exact (lin3xz4_law.law_high k j K J5 Rw Hb Hi)|]. split;[exact lean_three|exact (child_high Hb)].
 - apply Z.gt_lt in Hb. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as M2. destruct (Nat.eq_dec (u mod 2) 0) as [Ev|Od].
   + do 2 eexists. split;[exact (lin3xz3_inst.band_law k j K J5 Jm Ev Lo Hb Last)|]. split;[|exact (child_band Ev Hb)].
     intro M3. exfalso. clear -M3 Ev. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). lia.
   + assert (Od1:u mod 2=1) by lia. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia). assert (Hc:(100*y<=1066*X)%Z) by lia.
     do 2 eexists. split;[exact (lean_law Od1 Hc)|]. split;[exact lean_three|exact (child_odd Od1 Hc)].
Qed.
End Row.
