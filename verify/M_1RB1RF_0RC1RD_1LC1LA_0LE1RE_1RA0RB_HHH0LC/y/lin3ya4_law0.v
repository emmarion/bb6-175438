(* lin3ya4_law0, by hand (stage lin3ya4; child_both follows lin3xz3_zero.child_from, the three bands are the texts of lin3xz3_high.child_band, child_odd, child_high): THE LAWS OF lin3xz3_high WITH THE RAISED READING FROM FE AND F1.
   lin3xz3_zero.ChildF knows the raised row from FE only; a row above a one-short carry can be entered on F1.
   child_both : the reading of the slot, the guards and the digits give ChildF and lin3ya4_up1.UpLink.   law_both : every row priced between AP and the toll, date + 1 < deadline, has such a law.
   No level cap, no width, no test. *)
From L3 Require lin3xz3_high lin3ya4_up1 lin3xz3_zero lin3xz3_inst lin3xz3_band lin3xz3_adic lin3xz4_row lin3xz4_law lin3xz4_num lin3xy7_ap lin3ya4_lean0 lin3xv4_link lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_link lin3xy4_law lin3xx7_law lin3f79_base lin3f27_link lin3xu0_row.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e17_val lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e105_skel lin3e714_train lin3e93_sweep lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3e227_upper lin3e525_tick lin3xu0_state lin3xv6_kind.
Import ListNotations.
Local Notation AP := lin3e9_unit.AP.
Local Notation frontL := lin3xv4_read.frontL.
Local Notation zeroRead := lin3xz3_zero.zeroRead.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker tollL lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Definition RaiseC k j Sl f : Prop := raisedOK k j -> lin3ya4_up1.UpLink k j f (lin3xx7_law.lawRow k j (S (rM k j)) Sl).
Section Both.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Theorem child_both Sl f : 12<=rU k j -> S (rU k j)<rM k j -> 0<wideMarker (rD k j) (rR k j) (rM k j-1) -> lin3xz3_zero.rowG k j -> lin3e716_turn.digitOK (rD k j) (rR k j) (rM k j) -> (forall mg,rOK mg -> rOK (mg+1) -> zeroRead (dP (rD k j)) f Sl mg) ->
 lin3xz3_zero.ChildF k j Sl f /\ RaiseC k j Sl f.
Proof.
 intros X12 Jm Last Gd Dg Rd. split;[exact (lin3xz3_zero.child_from k j K J Sl f X12 Jm Last Gd Dg Rd)|].
 intros Rs f0 mg lo hi Nf M1 L64 Lo Hi. exists (mg+1)%Z. split;[lia|]. intros q s Q St0. destruct (lin3ya4_up1.front_rowAt _ _ _ _ _ Nf St0) as (fb & _ & St).
 pose proof (lin3xu0_row.row_wide k j K J) as Wd. pose proof (lin3ya2_lean.row_clear k j (S (rU k j)) K J ltac:(lia) ltac:(lia)) as Cl.
 assert (R0:rOK mg) by (unfold rOK;lia). assert (R1:rOK (mg+1)) by (unfold rOK;lia). pose proof (Nat.Div0.mul_div_le (rU k j) 2) as X2.
 unfold lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow in *. set (x:=rU k j) in *. set (m:=rM k j) in *. set (P:=dP (rD k j)) in *.
 assert (Pr:P+3<=(m-x)*(P+3)) by (rewrite <-(Nat.mul_1_l (P+3)) at 1;apply Nat.mul_le_mono_r;lia).
 destruct (lin3ya4_up1.turns_from k j K J (S x) (x/2) ltac:(lia) fb mg q s ltac:(lia) Jm Cl Dg (Gd m (le_n _) Last)) as (o1 & l1 & e1 & w & Run1 & A1 & W1 & W2 & D1);
  [|exact R0|lia|fold m P;replace (S m-S x) with (m-x) by lia;lia|exact St|].
 { destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|]. apply (Gd (S m) ltac:(fold m;lia)). replace (S m-1) with m by lia. exact (saved_pos k j m K J ltac:(fold m;lia) Sv). }
 fold m P in W1,W2. replace (S m-S x) with (m-x) in W1,W2 by lia.
 destruct (Rd mg R0 R1 w e1 ltac:(lia) ltac:(lia) A1) as (o3 & l3 & e3 & y & Run3 & M3 & Wy & D3).
 do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[lia|].
 intro T. unfold lin3xx7_law.lawRow. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
End Both.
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
Local Notation ready := (lin3xz3_high.ready k j K J5 Jm Last).
Local Notation floor49 := (lin3xz3_high.floor49 k j K J5).
Local Notation digits := (lin3xz3_high.digits k j K J5 Jm Last Lo).
Theorem child_band2 : u mod 2=0 -> (100*y<867*X)%Z -> lin3xz3_zero.ChildF k j (lin3xz3_band.bandSlot (lin3xz3_adic.floorR k j) d r u) (lin3xz3_band.bandFront P y u) /\ RaiseC k j (lin3xz3_band.bandSlot (lin3xz3_adic.floorR k j) d r u) (lin3xz3_band.bandFront P y u).
Proof.
 intros Ev Hb. pose proof floor49 as U. pose proof (lin3xz3_inst.band_row k j K J5 Jm Ev Lo Hb) as H.
 apply (child_both k j K J);[lia|exact Jm|exact Last| |exact digits|].
 - intros h Lh L1. exact (lin3xz3_zero.guards_row d r u h (S j) (ready h) ltac:(lia) ltac:(lia) Lo (lin3xz3_inst.band_marks k j K J5 Jm Ev Lo Hb h ltac:(lia) L1)).
 - intros mg R0 R1. destruct (lin3xz3_band.band_child d r u (S j) (lin3xz3_adic.floorR k j) H mg R0 R1) as (gr & Gr & A). exact (lin3xz3_zero.zero_slot0 _ _ _ _ _ Gr A).
Qed.
Theorem child_odd2 : u mod 2=1 -> (100*y<=1066*X)%Z -> lin3xz3_zero.ChildF k j leanS (lin3xv4_link.leanFront u) /\ RaiseC k j leanS (lin3xv4_link.leanFront u).
Proof.
 intros Od Hb. pose proof floor49 as U. pose proof (fun h Lh L1=>lin3xy7_ap.ap_date k j h K J ltac:(lia) Jm Od Lo Hb Lh L1) as H.
 apply (child_both k j K J);[lia|exact Jm|exact Last| |exact digits|].
 - intros h Lh L1. exact (lin3ya4_lean0.lean_guards d r u h (S j) (H h Lh L1)).
 - intros mg R0 R1 w s Q Lim St. pose proof (H m (le_n _) Last) as H0. pose proof (proj1 (proj1 (lin3xu0_row.row_reg k j K J))) as Big.
   pose proof (lin3ya8_z_xv4_link.slot_ok d r u m (S j) H0) as Sl. destruct (lin3ya8_z_xv4_link.drop_nums d r u m (S j) H0) as (N3 & N4).
   unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r u) as [[[j0 G] sa] sb]. destruct Sl as (Gg & Rs & Ff).
   destruct (lin3ya4_lean0.lean_slot P _ y G Big (lin3ya8_z_xv4_link.low_band d r u m (S j) H0) Hb N3 N4 Gg mg sa sb w s R0 R1 Rs Q ltac:(lia) St) as (o & l & e & y1 & Run & M & Wy & D).
   exists o,l,e,y1. split;[exact Run|]. split;[rewrite <-Ff;exact M|]. split;[lia|exact D].
Qed.
Theorem child_high2 : (867*X<=100*y)%Z -> lin3xz3_zero.ChildF k j leanS (lin3xv4_link.leanFront u) /\ RaiseC k j leanS (lin3xv4_link.leanFront u).
Proof.
 intros Hb. pose proof floor49 as U. pose proof (fun h Lh L1=>lin3xz4_law.high_date k j h K J5 Jm Lh L1 Hb Hi) as H.
 apply (child_both k j K J);[lia|exact Jm|exact Last| |exact digits|].
 - intros h Lh L1. exact (lin3xz3_zero.guards_row d r u h (S j) (ready h) ltac:(lia) ltac:(lia) Lo (lin3xz4_row.layers _ _ _ _ _ _ (H h Lh L1))).
 - intros mg R0 R1. pose proof (H m (le_n _) Last) as H0. pose proof H0 as (R & _ & _ & _ & _ & _ & _ & A & B & Fo & _). pose proof (proj1 R) as Rs.
   pose proof (lin3xz4_row.slot_ok _ _ _ _ _ _ H0) as Sl. destruct (lin3xz4_row.drop_nums _ _ _ _ _ _ H0) as (N3 & N4).
   unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r u) as [[[j0 G] sa] sb]. destruct Sl as (Gg & Rd & Ff). rewrite <-Ff.
   exact (lin3xz3_high.slot_zeroF P (lin3xz4_num.fr k j) _ y G Fo Rs (proj1 Rs) A B N3 N4 Gg mg sa sb R0 R1 Rd).
Qed.
Theorem law_both : exists Sl f,lin3xx7_law.LawF k j Sl f /\ (u mod 4=3 -> f=lin3f27_link.F1) /\ lin3xz3_zero.ChildF k j Sl f /\ RaiseC k j Sl f.
Proof.
 assert (Rw:lin3xy4_law.rowDate k j m) by exact (conj Jm (conj (le_n _) Last)).
 destruct (Z_le_gt_dec (867*X) (100*y)) as [Hb|Hb].
 - do 2 eexists. split;[exact (lin3xz4_law.law_high k j K J5 Rw Hb Hi)|]. split;[exact (lin3xz3_high.lean_three k j)|exact (child_high2 Hb)].
 - apply Z.gt_lt in Hb. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as M2. destruct (Nat.eq_dec (u mod 2) 0) as [Ev|Od].
   + do 2 eexists. split;[exact (lin3xz3_inst.band_law k j K J5 Jm Ev Lo Hb Last)|]. split;[|exact (child_band2 Ev Hb)].
     intro M3. exfalso. clear -M3 Ev. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). lia.
   + assert (Od1:u mod 2=1) by lia. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia). assert (Hc:(100*y<=1066*X)%Z) by lia.
     do 2 eexists. split;[exact (lin3xz3_high.lean_law k j K J5 Jm Last Lo Hi Od1 Hc)|]. split;[exact (lin3xz3_high.lean_three k j)|exact (child_odd2 Od1 Hc)].
Qed.
End Row.
